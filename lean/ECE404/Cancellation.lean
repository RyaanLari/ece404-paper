import ECE404.Dot
import ECE404.Walsh
import ECE404.Weights
import ECE404.Cut
import ECE404.Split
import ECE404.Sampling

/-!
At t = 3/10 we can prove the skip decision directly over the integers.
The bridge between the two halves has weight 7 or 3. Writing it as
5 + 2(-1)^(x_last + y_first) leaves two bilinear forms, each bounded
by Cauchy–Schwarz. This avoids assuming a singular-value decomposition.
-/
namespace ECE404.Cancellation
open ECE404.Dot ECE404.Walsh ECE404.Weights ECE404.Cut
open Classical

def cross (x : Word 18) (y : Word 20) := chi (pattern x) y

/-- Distinct rows are orthogonal because their character labels differ. -/
theorem rows (x z : Word 18) :
    isum (words 20) (fun y => cross x y * cross z y) =
      if x = z then (2:Int)^20 else 0 := by
  unfold cross
  rw [orth]
  by_cases h : x = z
  · simp [h]
  · have ne : pattern x ≠ pattern z := fun e => h (cut18_injective x z e)
    simp [ne, h]

/-- Absorbing a sign into a weight leaves the squared norm unchanged. -/
private theorem signed_norm {n : Nat} (l : Word (n+1) → Int) (hl : ∀ x, l x ^ 2 = 1) :
    isum (words (n+1)) (fun x => (weight x * l x)^2) = 2 * (58:Int)^n := by
  rw [← weight_sq n]
  refine isum_congr _ _ _ fun x _ => ?_
  have sq (v : Int) : v^2 = v*v := by simp [Int.pow_succ]
  rw [sq, show weight x * l x * (weight x * l x) =
    weight x * weight x * (l x * l x) by ac_rfl, ← sq, ← sq, hl, Int.mul_one]

def signedForm (l : Word 18 → Int) (r : Word 20 → Int) :=
  form (words 18) (words 20) cross (fun x => weight x * l x) (fun y => weight y * r y)

/-- Each form has magnitude at most 2^10 sqrt((2·58^17)(2·58^19)). -/
theorem bilinear (l : Word 18 → Int) (r : Word 20 → Int)
    (hl : ∀ x, l x ^ 2 = 1) (hr : ∀ y, r y ^ 2 = 1) :
    -(2048 * 58^18) ≤ signedForm l r ∧ signedForm l r ≤ 2048 * 58^18 := by
  have sq := form_bound (words 18) (words 20) cross
    (fun x => weight x * l x) (fun y => weight y * r y)
    (words_nodup 18) _ rows
  rw [signed_norm l hl, signed_norm r hr] at sq
  let M : Int := 2048 * 58^18
  have pos : 0 ≤ M := by decide
  have h : signedForm l r * signedForm l r ≤ M * M := by
    simpa only [signedForm, Int.pow_succ, Int.pow_zero, Int.one_mul] using sq
  constructor
  · apply Int.le_of_not_gt
    intro bad
    have h' : M < -(signedForm l r) := by omega
    have t := Int.mul_self_lt_mul_self pos h'
    rw [Int.neg_mul_neg] at t
    omega
  · apply Int.le_of_not_gt
    intro ht
    have t := Int.mul_self_lt_mul_self pos ht
    omega

/-- Raw sign sum with one factor 7 per copy and 3 per flip. The 18 and 20
    site weights cover all transitions except the one from site 17 to 18. -/
def numerator (g : Word 18 → Word 20 → Int) :=
  isum (words 20) fun y => isum (words 18) fun x =>
    weight x * (if x 17 = y 0 then 7 else 3) * weight y * g x y

def twisted {n : Nat} (i : Fin n) (f : Word n → Int) (x : Word n) := f x * pm (x i)

private theorem twist_unit {n : Nat} (i : Fin n) (f : Word n → Int)
    (h : ∀ x, f x ^ 2 = 1) (x : Word n) : twisted i f x ^ 2 = 1 := by
  unfold twisted pm
  cases x i <;> simpa [Int.pow_succ,Int.neg_mul_neg] using h x

private theorem bridge (a b : Bool) :
    (if a = b then (7:Int) else 3) = 5 + 2 * (pm a * pm b) := by
  cases a <;> cases b <;> decide

theorem separate (l : Word 18 → Int) (r : Word 20 → Int) :
    numerator (fun x y => l x * cross x y * r y) =
    5 * signedForm l r + 2 * signedForm (twisted 17 l) (twisted 0 r) := by
  unfold numerator signedForm form
  rw [← isum_mul_left, ← isum_mul_left, ← isum_add]
  refine isum_congr _ _ _ fun y _ => ?_
  rw [← isum_mul_right, ← isum_mul_right, ← isum_mul_left, ← isum_mul_left, ← isum_add]
  refine isum_congr _ _ _ fun x _ => ?_
  unfold twisted
  rw [bridge, Int.mul_add, Int.add_mul, Int.add_mul]
  dsimp only
  congr 1 <;> ac_rfl

/-- Denominator for the scaled expectation, including 0.22 and the fair bit. -/
def denom : Int := 100 * (2 * 10^37)

theorem bound (l : Word 18 → Int) (r : Word 20 → Int)
    (hl : ∀ x, l x ^ 2 = 1) (hr : ∀ y, r y ^ 2 = 1) :
    let N := numerator (fun x y => l x * cross x y * r y)
    (-8701) * denom < 1000000 * (22*N) ∧ 1000000 * (22*N) < 8701 * denom := by
  dsimp only
  rw [separate]
  have p := bilinear l r hl hr
  have q := bilinear _ _ (twist_unit 17 l hl) (twist_unit 0 r hr)
  unfold denom
  omega

/-- A constant score one gives the denominator before multiplication
    by 22/100. This checks the fair initial bit and all 37 transitions. -/
theorem normalization : numerator (fun _ _ => 1) = 2 * 10^37 := by
  unfold numerator
  simp only [Int.mul_one, Int.mul_assoc]
  rw [isum_swap (words 20) (words 18)
    (fun y x => weight x * ((if x 17 = y 0 then 7 else 3) * weight y))]
  simp only [isum_mul_left, conditional_total, isum_mul_right, weight_total]
  decide

/-- The actual 38-qubit expectation is scaled z / denom. -/
def scaled (z : Complement.Bits) := 22 * numerator (Split.maskedSign z)

/-- For the actual graph, every bit mask has |C| < 0.008701 at t = 0.30. -/
theorem certifies_zero (z : Complement.Bits) :
    (-8701) * denom < 1000000 * scaled z ∧ 1000000 * scaled z < 8701 * denom := by
  obtain ⟨l, r, hl, hr, h⟩ := Split.factor_sign z
  have factor : Split.maskedSign z = fun x y => l x * cross x y * r y :=
    funext fun x => funext (h x)
  rw [scaled, factor]
  exact bound l r hl hr

/-- For this graph and target, no IID positive-sign probability a/(a+b)
    can give the ordinary twelve-sample average success above 924/4096. -/
theorem sample_ceiling (z : Complement.Bits) (a b : Nat) (pos : 0 < a+b) :
    0 < Sampling.draws a b (fun _ => 1) 12 0 ∧
    4096 * Sampling.draws a b (fun k =>
      if Sampling.succeeds (scaled z) denom k then 1 else 0) 12 0 ≤
      924 * Sampling.draws a b (fun _ => 1) 12 0 := by
  have h := certifies_zero z
  exact Sampling.success_probability_bound a b pos (scaled z) denom
    (by decide) (Int.le_of_lt h.1) (Int.le_of_lt h.2)

end ECE404.Cancellation
