import Std

/-! The ordinary mean of twelve independent signs.
All probabilities are exact fractions. Multiplying through by their positive
denominators lets the proofs use only integers and natural numbers. -/
namespace ECE404.Sampling

/-- Write the true mean as c/d with d > 0. With k positive signs, the sample
mean is 22(2k - 12)/1200. The two inequalities express error at most 1/100. -/
def succeeds (c d : Int) (k : Nat) : Prop :=
  let delta := 22 * (2 * (k : Int) - 12) * d - 1200 * c
  (-12) * d ≤ delta ∧ delta ≤ 12 * d

/-- The true mean may be anywhere in [-0.008701, 0.008701]. -/
theorem succeeds_iff_six (c d : Int) (hd : 0 < d)
    (lo : -8701 * d ≤ 1000000 * c) (hi : 1000000 * c ≤ 8701 * d)
    (k : Nat) : succeeds c d k ↔ k = 6 := by
  unfold succeeds
  have h0 : 0 ≤ d := by omega
  constructor
  · intro h
    by_cases hk : k < 6
    · have hneg : 22 * (2 * (k : Int) - 12) ≤ -44 := by omega
      have := Int.mul_le_mul_of_nonneg_right hneg h0
      omega
    · by_cases hk' : 6 < k
      · have hpos : 44 ≤ 22 * (2 * (k : Int) - 12) := by omega
        have := Int.mul_le_mul_of_nonneg_right hpos h0
        omega
      · omega
  · rintro rfl
    simp
    omega

/-- A draw has integer weights a for positive and b for negative. Split
ordered sequences by their first sign. This is the probability numerator
for exactly i positives and j negatives, with denominator (a+b)^(i+j). -/
def weight (a b : Nat) : Nat → Nat → Nat
  | 0, j => b ^ j
  | i+1, 0 => a ^ (i+1)
  | i+1, j+1 => a * weight a b i (j+1) + b * weight a b (i+1) j

/-- Setting a = b = 1 counts sequences. Every sequence with the prescribed
counts contributes the same product of weights. -/
theorem weight_factor (a b i j : Nat) :
    weight a b i j = weight 1 1 i j * a ^ i * b ^ j := by
  induction i generalizing j with
  | zero => simp [weight]
  | succ i ih =>
    induction j with
    | zero => simp [weight]
    | succ j jh =>
      rw [weight.eq_3, weight.eq_3, ih, jh]
      simp only [Nat.one_mul, Nat.add_mul, Nat.pow_succ]
      ac_rfl

theorem balanced_count : weight 1 1 6 6 = 924 := by simp [weight]

/-- The cleared form of p(1-p) ≤ 1/4 for p = a/(a+b).
Writing the larger weight as the smaller plus a gap leaves the square
of that gap as the nonnegative difference. -/
theorem quarter (a b : Nat) : 4 * (a*b) ≤ (a+b)^2 := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_comm c a]
    omega
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_comm c b]
    omega

/-- The probability of six positives out of twelve is at most 924/4096.
For probabilities take a+b > 0. The polynomial inequality also holds at zero. -/
theorem balanced_bound (a b : Nat) :
    4096 * weight a b 6 6 ≤ 924 * (a+b)^12 := by
  have h := Nat.pow_le_pow_left (quarter a b) 6
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at h
  rw [weight_factor, balanced_count]
  calc
    _ = 924 * (4 ^ 6 * (a ^ 6 * b ^ 6)) := by
      change 4 ^ 6 * (924 * a ^ 6 * b ^ 6) = _
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left 924 h

/-- Each independent draw branches with the same two integer weights.
The argument k counts positives already drawn, n counts draws remaining. -/
def draws (a b : Nat) (payoff : Nat → Nat) : Nat → Nat → Nat
  | 0, k => payoff k
  | n+1, k => a * draws a b payoff n (k+1) + b * draws a b payoff n k

theorem normalization (a b n k : Nat) :
    draws a b (fun _ => 1) n k = (a+b)^n := by
  induction n generalizing k with
  | zero => simp [draws]
  | succ n ih => rw [draws, ih, ih, ← Nat.add_mul, Nat.pow_succ, Nat.mul_comm]

instance (c d : Int) (k : Nat) : Decidable (succeeds c d k) := by
  unfold succeeds
  infer_instance

/-- This evaluates the acceptance predicate on all ordered sign sequences.
The zero-weight branches disappear, leaving exactly the balanced sequences. -/
theorem success_weight (a b : Nat) (c d : Int) (hd : 0 < d)
    (lo : -8701 * d ≤ 1000000 * c) (hi : 1000000 * c ≤ 8701 * d) :
    draws a b (fun k => if succeeds c d k then 1 else 0) 12 0 = weight a b 6 6 := by
  simp only [succeeds_iff_six c d hd lo hi]
  simp [draws, weight, Nat.pow_succ, Nat.mul_assoc]

/-- For every rational positive-sign probability a/(a+b), the probability
of meeting tolerance is at most 924/4096. The hypothesis on the target c/d
is exactly what the separate cut estimate supplies for this input. -/
theorem success_probability_bound (a b : Nat) (h : 0 < a+b)
    (c d : Int) (hd : 0 < d)
    (lo : -8701 * d ≤ 1000000 * c) (hi : 1000000 * c ≤ 8701 * d) :
    0 < draws a b (fun _ => 1) 12 0 ∧
    4096 * draws a b (fun k => if succeeds c d k then 1 else 0) 12 0 ≤
      924 * draws a b (fun _ => 1) 12 0 := by
  rw [normalization, success_weight a b c d hd lo hi]
  exact ⟨Nat.pow_pos h, balanced_bound a b⟩

end ECE404.Sampling
