import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ProbabilityTheory.StockYogo7943

open Finset

private noncomputable def h2x : ℝ := 1651 / 250
private noncomputable def h2q : ℝ := 1609 / 1000

private noncomputable def twoUpper : ℝ :=
  (∑ j ∈ range 16, (h2x + h2q) ^ j / j.factorial) +
    2 * (h2x + h2q) ^ (16 : ℕ) / (16 : ℕ).factorial

private noncomputable def twoSum (N : ℕ) : ℝ :=
  ∑ n ∈ range N, (h2q ^ n / n.factorial) *
    ∑ j ∈ range (n + 1), h2x ^ j / j.factorial

/-- Bound the positive exponential sum by 16 terms and a geometric tail. -/
private theorem two_exp_upper : Real.exp (h2x + h2q) ≤ twoUpper := by
  have hnorm : ‖((h2x + h2q : ℝ) : ℂ)‖ / (16 : ℕ).succ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num [h2x, h2q]
  have htail :
      |Real.exp (h2x + h2q) -
        (∑ j ∈ range 16, (h2x + h2q) ^ j / j.factorial)| ≤
      |h2x + h2q| ^ (16 : ℕ) / (16 : ℕ).factorial * 2 := by
    convert Complex.exp_bound' hnorm <;> norm_cast
  have hsumpos : 0 ≤ h2x + h2q := by norm_num [h2x, h2q]
  have hi := (abs_le.mp htail).2
  rw [abs_of_nonneg hsumpos] at hi
  unfold twoUpper
  nlinarith only [hi]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
private theorem two_finite_comparison : twoUpper < 20 * twoSum 9 := by
  norm_num [twoUpper, twoSum, h2x, h2q, Finset.sum_range_succ, Nat.factorial]

/-- The real exponential times the finite polynomial exceeds .05 after nine
positive summands. The result also applies to the original 33-term witness.
It is not yet a statement about the noncentral chi-square law. -/
theorem two_real_survival_certificate (N : ℕ) (hN : 9 ≤ N) :
    (1/20 : ℝ) < Real.exp (-((1651 / 250 : ℝ) + 1609 / 1000)) *
      ∑ n ∈ range N, (((1609 / 1000 : ℝ) ^ n) / n.factorial) *
        ∑ j ∈ range (n + 1), (1651 / 250 : ℝ) ^ j / j.factorial := by
  change (1/20 : ℝ) < Real.exp (-(h2x + h2q)) * twoSum N
  have hsum : twoSum 9 ≤ twoSum N := by
    unfold twoSum
    apply Finset.sum_le_sum_of_subset_of_nonneg (range_mono hN)
    intro n _ _
    unfold h2x h2q
    positivity
  rw [Real.exp_neg, inv_mul_eq_div, lt_div_iff₀ (Real.exp_pos _)]
  have hnum := two_exp_upper.trans_lt two_finite_comparison
  linarith only [hnum, hsum]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
private theorem two_finite_comparison_below :
    20 * twoSum 8 < ∑ j ∈ range 19, (h2x + h2q) ^ j / j.factorial := by
  norm_num [twoSum, h2x, h2q, Finset.sum_range_succ, Nat.factorial]

/-- Before nine summands the finite formula cannot exceed .05 even with
the exact exponential. This is minimality for this particular truncation. -/
theorem two_real_survival_certificate_minimal (N : ℕ) (hN : N < 9) :
    Real.exp (-((1651 / 250 : ℝ) + 1609 / 1000)) *
        (∑ n ∈ range N, (((1609 / 1000 : ℝ) ^ n) / n.factorial) *
          ∑ j ∈ range (n + 1), (1651 / 250 : ℝ) ^ j / j.factorial) <
      1 / 20 := by
  change Real.exp (-(h2x + h2q)) * twoSum N < (1/20 : ℝ)
  have hsum : twoSum N ≤ twoSum 8 := by
    unfold twoSum
    apply Finset.sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_of_lt_succ hN))
    intro n _ _
    unfold h2x h2q
    positivity
  have hlower := Real.sum_le_exp_of_nonneg
    (show 0 ≤ h2x + h2q by norm_num [h2x, h2q]) 19
  have hnum := two_finite_comparison_below.trans_le hlower
  rw [Real.exp_neg, inv_mul_eq_div, div_lt_iff₀ (Real.exp_pos _)]
  linarith only [hnum, hsum]

#print axioms two_real_survival_certificate_minimal

#print axioms two_real_survival_certificate

end ProbabilityTheory.StockYogo7943

