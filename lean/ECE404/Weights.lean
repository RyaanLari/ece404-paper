import ECE404.Dot

/-! At t = 3/10 a repeated bit contributes 7 and a changed bit contributes 3
    to the integer numerator. A fair first bit gives the common denominator
    2 · 10^n on words with n transitions. -/
namespace ECE404.Weights
open ECE404.Dot

/-- Product of adjacent transition weights on a nonempty word. -/
def weight : {n : Nat} → Word (n+1) → Int
  | 0, _ => 1
  | n+1, x => (if x 0 = x 1 then 7 else 3) *
      weight (fun i : Fin (n+1) => x i.succ)

theorem weight_cons {n : Nat} (b : Bool) (x : Word (n+1)) :
    weight (consBit b x) = (if b = x 0 then 7 else 3) * weight x := by
  rw [weight, ← Fin.succ_zero_eq_one]
  simp only [consBit, Fin.cases_zero, Fin.cases_succ]

private theorem append_sum (xs ys : List Int) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_assoc]

/-- Summing the two possible new leading bits multiplies each suffix
contribution by the same factor q, regardless of that suffix's first bit. -/
private theorem prefix_step {n : Nat} (xs : List (Word (n+1))) (f : Int → Int) (q : Int)
    (step : ∀ v, f (7*v) + f (3*v) = f v * q) :
    isum (xs.map (consBit false) ++ xs.map (consBit true)) (fun x => f (weight x)) =
    isum xs (fun x => f (weight x)) * q := by
  simp only [isum, List.map_append, append_sum, List.map_map, Function.comp_def]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : f (weight (consBit false x)) + f (weight (consBit true x)) =
        f (weight x) * q := by
      rw [weight_cons, weight_cons]
      cases h : x 0
      · simpa using step (weight x)
      · rw [Int.add_comm]
        simpa using step (weight x)
    simp only [List.map_cons, List.sum_cons, Int.add_mul]
    rw [← hx, ← ih]
    ac_rfl

private theorem sum_by_transitions (n : Nat) (f : Int → Int) (q : Int)
    (start : f 1 = 1) (step : ∀ v, f (7*v) + f (3*v) = f v * q) :
    isum (words (n+1)) (fun x => f (weight x)) = 2 * q^n := by
  induction n with
  | zero => simp [isum, words, weight, start]
  | succ n ih =>
    rw [words, prefix_step _ f q step, ih, Int.pow_succ, Int.mul_assoc]

/-- Total unnormalized weight, including both choices of first bit. -/
theorem weight_total (n : Nat) :
    isum (words (n+1)) (fun x => weight x) = 2 * (10:Int)^n := by
  apply sum_by_transitions n (fun v => v) 10 rfl
  intro v
  omega

/-- Squaring the transition weights changes the per-step factor from 10
to 7² + 3² = 58. -/
theorem weight_sq (n : Nat) :
    isum (words (n+1)) (fun x => (weight x)^2) = 2 * (58:Int)^n := by
  apply sum_by_transitions n (fun v => v^2) 58 (by decide)
  intro v
  have square (x : Int) : x^2 = x*x := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  simp only [square]
  rw [show 7*v*(7*v) = 7*7*(v*v) by ac_rfl,
      show 3*v*(3*v) = 3*3*(v*v) by ac_rfl, ← Int.add_mul, Int.mul_comm]
  rfl

private theorem split_head (n : Nat) (f : Word (n+1) → Int) :
    isum (words (n+1)) f =
    isum (words n) (fun x => f (consBit false x)) +
    isum (words n) (fun x => f (consBit true x)) := by
  rw [words]
  simp only [isum, List.map_append, append_sum, List.map_map, Function.comp_def]

/-- Conditional on the preceding bit b, each extra site contributes a
factor of 10 to the sum, including the transition from b to the first site. -/
theorem conditional_total (n : Nat) (b : Bool) :
    isum (words (n+1)) (fun y => (if b = y 0 then (7:Int) else 3) * weight y) =
    10^(n+1) := by
  induction n generalizing b with
  | zero => cases b <;> decide
  | succ n ih =>
    rw [split_head]
    have head (c : Bool) (x : Word (n+1)) : consBit c x 0 = c := rfl
    simp only [head, weight_cons, isum_mul_left, ih]
    rw [← Int.add_mul, Int.pow_succ 10 (n+1), Int.mul_comm]
    cases b <;> rfl

end ECE404.Weights
