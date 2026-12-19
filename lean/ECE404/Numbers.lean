import Std

/-! Exact arithmetic for selected inequalities in the 38-qubit example.
    Positive denominators have been cleared. No floating-point computation. -/
namespace ECE404

/-- 0.22 [1 - (999/1000)^37] < 0.007996, after clearing denominators. -/
theorem tail_at_one_in_a_thousand :
    22 * (1000^37 - 999^37) * 1000000 < 7996 * 100 * 1000^37 := by decide

/-- At t = 3/10, B = (22/100) 2^10 (7/10) (58/100)^18 < 1/100. -/
theorem zero_at_three_tenths :
    22 * 2^10 * 7 * 58^18 < 10 * 100^18 := by decide

/-- The largest balanced-outcome probability for 12 independent signs is
    at most 22.56% once the analytic bound 924/4096 has been established. -/
theorem balanced_probability_rounding :
    924 * 10000 < 2256 * 4096 := by decide

/-- At cut rank at least 14, the derived inequality implies the integer bound.
    The rank premise and the analytic reduction are separate obligations. -/
theorem all_orders_rounding (b : Nat)
    (h : 2^13 * 241 ≤ 484 * b) : 4080 ≤ b := by
  change 1974272 ≤ 484 * b at h
  omega

/-- Corresponding implication for rank at least 18 in chain order. -/
theorem chain_order_rounding (b : Nat)
    (h : 2^17 * 241 ≤ 484 * b) : 65266 ≤ b := by
  change 31588352 ≤ 484 * b at h
  omega

end ECE404
