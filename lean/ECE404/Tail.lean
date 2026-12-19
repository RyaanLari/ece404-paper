import ECE404.Instance

/-!
The two-string approximation, Eqs. (8) and (9).

Use nonnegative integer weights c for copying and f for flipping. Write d = c+f.
For d > 0, the actual flip probability is f/d. Both first bits get weight one.
All bounds below use exact numerators, with the same positive denominator
for the true value and its estimate. No enumeration of the 2^38 words is needed.
-/
namespace ECE404.Tail
open ECE404.Complement

/-- Prefix a bit to a word. Only indices 0 through n matter for an n-step chain. -/
def prepend (b : Bool) (x : Bits) : Bits
  | 0 => b
  | i+1 => x i

/-- Sum the scores of all continuations of a given initial bit, multiplying
    each path by c for every copy and f for every flip. The final bit pads
    unused positions, which the 38-site graph never reads. -/
def paths (c f : Nat) : Nat → Bool → (Bits → Int) → Int
  | 0, b, g => g (fun _ => b)
  | k+1, b, g =>
    (c : Int) * paths c f k b (fun x => g (prepend b x)) +
    (f : Int) * paths c f k (!b) (fun x => g (prepend b x))

/-- Evaluate the paths with constant score one to check the normalization. -/
theorem total (c f k : Nat) (b : Bool) :
    paths c f k b (fun _ => 1) = ((c + f : Nat) : Int)^k := by
  induction k generalizing b with
  | zero => simp [paths]
  | succ k ih =>
    rw [paths, ih, ih, ← Int.add_mul, ← Int.ofNat_add, Int.pow_succ, Int.mul_comm]

theorem paths_bound (c f k : Nat) (b : Bool) (g : Bits → Int)
    (unit : ∀ x, (g x).natAbs ≤ 1) :
    (paths c f k b g).natAbs ≤ (c+f)^k := by
  induction k generalizing b g with
  | zero => simpa [paths] using unit (fun _ => b)
  | succ k ih =>
    rw [paths]
    refine Nat.le_trans (Int.natAbs_add_le _ _) ?_
    simp only [Int.natAbs_mul, Int.natAbs_ofNat]
    rw [Nat.pow_succ, Nat.mul_comm ((c+f)^k), Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left c (ih _ _ (fun x => unit (prepend b x))))
      (Nat.mul_le_mul_left f (ih _ _ (fun x => unit (prepend b x))))

/-- Bound the residual after retaining the no-flip path. At the next step
    the copy branch retains its own no-flip path, while the flip branch
    is discarded in full. Adding the retained mass avoids truncated subtraction. -/
theorem one_branch (c f k : Nat) (b : Bool) (g : Bits → Int)
    (unit : ∀ x, (g x).natAbs ≤ 1) :
    (paths c f k b g - (c : Int)^k * g (fun _ => b)).natAbs + c^k ≤ (c+f)^k := by
  induction k generalizing b g with
  | zero => simp [paths]
  | succ k ih =>
    let h := fun x => g (prepend b x)
    have hu : ∀ x, (h x).natAbs ≤ 1 := fun x => unit (prepend b x)
    have same : h (fun _ => b) = g (fun _ => b) := by
      have he : prepend b (fun _ => b) = (fun _ => b) := by
        funext i
        cases i <;> rfl
      simp only [h, he]
    have keep := ih b h hu
    rw [same] at keep
    have flip := paths_bound c f k (!b) h hu
    rw [paths, Int.pow_succ, Int.mul_comm ((c : Int)^k), Int.mul_assoc,
      Int.add_comm, Int.add_sub_assoc, ← Int.mul_sub]
    refine Nat.le_trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) ?_
    simp only [Int.natAbs_mul, Int.natAbs_ofNat]
    rw [Nat.pow_succ, Nat.mul_comm (c^k), Nat.add_assoc, ← Nat.mul_add,
      Nat.pow_succ, Nat.mul_comm ((c+f)^k), Nat.add_mul, Nat.add_comm (c * (c+f)^k)]
    exact Nat.add_le_add (Nat.mul_le_mul_left f flip) (Nat.mul_le_mul_left c keep)

/-- Each of the two initial bits carries half the probability. -/
def both (c f k : Nat) (g : Bits → Int) :=
  paths c f k false g + paths c f k true g

def retained (c k : Nat) (g : Bits → Int) :=
  (c : Int)^k * (g (fun _ => false) + g (fun _ => true))

/-- The two-string bound for any number of transitions and any bounded score. -/
theorem two_strings (c f k : Nat) (g : Bits → Int) (unit : ∀ x, (g x).natAbs ≤ 1) :
    (both c f k g - retained c k g).natAbs + 2 * c^k ≤ 2 * (c+f)^k := by
  have h0 := one_branch c f k false g unit
  have h1 := one_branch c f k true g unit
  have rearrange (a b x y : Int) : a + b - (x + y) = (a - x) + (b - y) := by omega
  rw [both, retained, Int.mul_add, rearrange]
  refine Nat.le_trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) ?_
  omega

/-- Apply a bit mask before reading the sign of the specified graph. -/
def masked (z x : Bits) := sign edges38 (fun i => x i ^^ z i)

def estimate (c : Nat) (z : Bits) :=
  (c : Int)^37 * (sign edges38 z + sign edges38 (fun i => !(z i)))

theorem graph_tail (c f : Nat) (z : Bits) :
    (both c f 37 (masked z) - estimate c z).natAbs + 2 * c^37 ≤ 2 * (c+f)^37 := by
  have unit : ∀ x, (masked z x).natAbs ≤ 1 := by
    intro x
    unfold masked sign
    split <;> decide
  have h := two_strings c f 37 (masked z) unit
  simpa only [retained, estimate, masked, Bool.false_xor, Bool.true_xor] using h

/-- For f/d ≤ 1/1000 the retained mass is at least (999/1000)^37.
    Use the exact numerator bound 0.007996 with denominators cleared. -/
private theorem cutoff (D K err : Nat) (pos : D > 0)
    (retains : 999^37 * D ≤ 1000^37 * K) (tail : err + 2*K ≤ 2*D) :
    1000000 * (22 * err) < 7996 * (100 * (2*D)) := by
  omega

/-- For every mask z and rational t=f/(c+f) in [0,0.001], the error
    in the weighted expectation is strictly less than 0.007996.
    The common denominator for C and its approximation is 100*2*(c+f)^37. -/
theorem accurate38 (c f : Nat) (z : Bits) (pos : 0 < c+f)
    (small : 1000*f ≤ c+f) :
    1000000 * (22 * (both c f 37 (masked z) - estimate c z).natAbs) <
      7996 * (100 * (2 * (c+f)^37)) := by
  have copy : 999 * (c+f) ≤ 1000 * c := by omega
  have h := Nat.pow_le_pow_left copy 37
  rw [Nat.mul_pow, Nat.mul_pow] at h
  exact cutoff _ _ _ (Nat.pow_pos pos) h (graph_tail c f z)

/-- For the unmasked case at t=0.001, dropping the entire term would
    miss more than 0.204. This compares the actual weighted sum to 204/1000. -/
theorem cannot_skip :
    204 * (100 * (2 * (1000:Int)^37)) <
      1000 * (22 * both 999 1 37 (masked (fun _ => false))) := by
  have h := graph_tail 999 1 (fun _ => false)
  have signs : estimate 999 (fun _ => false) = 2 * (999 : Int)^37 := by
    unfold estimate
    rw [sign_complement38]
    have zero : sign edges38 (fun _ => false) = 1 := by decide +kernel
    rw [zero]
    decide
  rw [signs] at h
  omega

end ECE404.Tail
