import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ProbabilityTheory.StockYogo7943

open Finset

private noncomputable def h4x : ℝ := 1651 / 125
private noncomputable def h4q : ℝ := 99 / 20

private noncomputable def fourUpper : ℝ :=
  (∑ j ∈ range 36, (h4x + h4q) ^ j / j.factorial) +
    2 * (h4x + h4q) ^ (36 : ℕ) / (36 : ℕ).factorial

private noncomputable def fourSum (N : ℕ) : ℝ :=
  ∑ n ∈ range N, (h4q ^ n / n.factorial) *
    ∑ j ∈ range (n + 2), h4x ^ j / j.factorial

/-- Bound the positive exponential sum by 36 terms and a geometric tail. -/
private theorem four_exp_upper : Real.exp (h4x + h4q) ≤ fourUpper := by
  have hnorm : ‖((h4x + h4q : ℝ) : ℂ)‖ / (36 : ℕ).succ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num [h4x, h4q]
  have htail :
      |Real.exp (h4x + h4q) -
        (∑ j ∈ range 36, (h4x + h4q) ^ j / j.factorial)| ≤
      |h4x + h4q| ^ (36 : ℕ) / (36 : ℕ).factorial * 2 := by
    convert Complex.exp_bound' hnorm <;> norm_cast
  have hsumpos : 0 ≤ h4x + h4q := by norm_num [h4x, h4q]
  have hi := (abs_le.mp htail).2
  rw [abs_of_nonneg hsumpos] at hi
  unfold fourUpper
  nlinarith only [hi]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
private theorem four_finite_comparison : fourUpper < 20 * fourSum 13 := by
  norm_num [fourUpper, fourSum, h4x, h4q, Finset.sum_range_succ, Nat.factorial]

/-- The real exponential times the finite polynomial exceeds .05 after thirteen
positive summands. The result also applies to the original 33-term witness.
It is not yet a statement about the noncentral chi-square law. -/
theorem four_real_survival_certificate (N : ℕ) (hN : 13 ≤ N) :
    (1/20 : ℝ) < Real.exp (-((1651 / 125 : ℝ) + 99 / 20)) *
      ∑ n ∈ range N, (((99 / 20 : ℝ) ^ n) / n.factorial) *
        ∑ j ∈ range (n + 2), (1651 / 125 : ℝ) ^ j / j.factorial := by
  change (1/20 : ℝ) < Real.exp (-(h4x + h4q)) * fourSum N
  have hsum : fourSum 13 ≤ fourSum N := by
    unfold fourSum
    apply Finset.sum_le_sum_of_subset_of_nonneg (range_mono hN)
    intro n _ _
    unfold h4x h4q
    positivity
  rw [Real.exp_neg, inv_mul_eq_div, lt_div_iff₀ (Real.exp_pos _)]
  have hnum := four_exp_upper.trans_lt four_finite_comparison
  linarith only [hnum, hsum]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
private theorem four_finite_comparison_below :
    20 * fourSum 12 < ∑ j ∈ range 36, (h4x + h4q) ^ j / j.factorial := by
  norm_num [fourSum, h4x, h4q, Finset.sum_range_succ, Nat.factorial]

/-- Before thirteen summands the finite formula cannot exceed .05 even with
the exact exponential. This is minimality for this particular truncation. -/
theorem four_real_survival_certificate_minimal (N : ℕ) (hN : N < 13) :
    Real.exp (-((1651 / 125 : ℝ) + 99 / 20)) *
        (∑ n ∈ range N, (((99 / 20 : ℝ) ^ n) / n.factorial) *
          ∑ j ∈ range (n + 2), (1651 / 125 : ℝ) ^ j / j.factorial) <
      1 / 20 := by
  change Real.exp (-(h4x + h4q)) * fourSum N < (1/20 : ℝ)
  have hsum : fourSum N ≤ fourSum 12 := by
    unfold fourSum
    apply Finset.sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_of_lt_succ hN))
    intro n _ _
    unfold h4x h4q
    positivity
  have hlower := Real.sum_le_exp_of_nonneg
    (show 0 ≤ h4x + h4q by norm_num [h4x, h4q]) 36
  have hnum := four_finite_comparison_below.trans_le hlower
  rw [Real.exp_neg, inv_mul_eq_div, div_lt_iff₀ (Real.exp_pos _)]
  linarith only [hnum, hsum]

#print axioms four_real_survival_certificate_minimal

#print axioms four_real_survival_certificate

end ProbabilityTheory.StockYogo7943

