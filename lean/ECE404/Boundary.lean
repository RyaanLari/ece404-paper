import Std

/-!
Algebra behind the Schmidt calculation. The scalar operations are abstract.
The facts used about them appear as theorem hypotheses, so Lean does not
need an external real-analysis library or any new axioms.
-/

namespace ECE404

section Weights

variable {R : Type} [Add R] [Mul R] [OfNat R 1]

/-- Masses of prefixes ending in 0 and 1, with the first bit given mass
    h each. s is the probability of staying and f of flipping. -/
def prefixMass (s f h : R) : Nat → R × R
  | 0 => (h, h)
  | n+1 =>
    let (a,b) := prefixMass s f h n
    (a*s + b*f, b*s + a*f)

/-- Mass of all continuations, conditional on the starting bit 0 or 1.
    A fixed starting bit with zero more transitions has mass one. -/
def suffixMass (s f : R) : Nat → R × R
  | 0 => (1, 1)
  | n+1 =>
    let (a,b) := suffixMass s f n
    (s*a + f*b, s*b + f*a)

/-- A uniform first bit (h = 1/2) remains uniform at every position. -/
theorem prefix_uniform
    (distrib : ∀ x y z : R, x * (y + z) = x * y + x * z)
    (mul_one : ∀ x : R, x * 1 = x)
    (s f h : R) (normalized : s + f = 1) (n : Nat) :
    prefixMass s f h n = (h,h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixMass, ih, ← distrib, normalized, mul_one]

/-- The squared norm of the conditional continuation vector is one. -/
theorem suffix_normalized
    (mul_one : ∀ x : R, x * 1 = x)
    (s f : R) (normalized : s + f = 1) (n : Nat) :
    suffixMass s f n = (1,1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [suffixMass, ih, mul_one, normalized]

end Weights

/-- The four entries of T Tᵀ for the real matrix with rows (a,b) and (b,-a).
    The remaining move from the normalized Gram matrix to the Schmidt
    coefficients is the linear algebra argument in the paper. -/
theorem row_gram {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1]
    (add_comm : ∀ x y : R, x+y = y+x)
    (mul_comm : ∀ x y : R, x*y = y*x)
    (mul_neg : ∀ x y : R, x*(-y) = -(x*y))
    (neg_sq : ∀ x : R, (-x)*(-x) = x*x)
    (cancel : ∀ x : R, x + (-x) = 0)
    (a b : R) (unit : a*a + b*b = 1) :
    a*a + b*b = 1 ∧ a*b + b*(-a) = 0 ∧
    b*a + (-a)*b = 0 ∧ b*b + (-a)*(-a) = 1 := by
  refine ⟨unit, ?_, ?_, ?_⟩
  · rw [mul_neg, mul_comm b a, cancel]
  · rw [mul_comm (-a) b, mul_neg, cancel]
  · rw [neg_sq, add_comm, unit]

end ECE404
