import StockYogoEvenWeight
import StockYogoUpperGamma
import StockYogoFourArithmetic

namespace ProbabilityTheory.StockYogo7943EvenWeight

open MeasureTheory Set
open scoped NNReal ENNReal

/-- The independently verified exterior-integral and arithmetic inputs
discharge both assumptions of the k=4 witness except the radial comparison. -/
theorem four_tail_witness_of_radial
    (hRadial : HalfRadialComparison (99 / 10) 13) :
    (1 / 20 : ℝ) <
      (noncentralChiSquared 4 (99 / 10) (Ioi (3302 / 125))).toReal := by
  refine (show 2 * (1651 / 125 : ℝ) = 3302 / 125 by norm_num) ▸
    four_witness_of_radial_exterior_arithmetic hRadial
      (x := (1651 / 125 : ℝ)) (p := (1 / 20 : ℝ)) (by norm_num) ?_ ?_
  · intro j _
    have hg : 0 ≤ (1651 / 125 : ℝ) := by norm_num
    exact ⟨StockYogo7943.integrableOn_exp_neg_mul_pow_Ioi _ hg j,
      StockYogo7943.integral_exp_neg_mul_pow_Ioi _ hg j⟩
  · have hq : (((99 / 10 : ℝ≥0) : ℝ) / 2) = 99 / 20 := by norm_num
    rw [hq]
    exact StockYogo7943.four_real_survival_certificate 13 le_rfl

/-- Conditional precise pinned CDF witness. The finite arithmetic and
analytic integration are no longer hypotheses. -/
theorem four_cdf_witness_of_radial (hRadial : HalfRadialComparison (99 / 10) 13) :
    cdf (noncentralChiSquared 4 (99 / 10)) (4 * (1651 / 250 : ℝ)) < 19 / 20 := by
  let μ := noncentralChiSquared 4 (99 / 10)
  let t : ℝ := 3302 / 125
  change cdf μ (4 * (1651 / 250 : ℝ)) < 19 / 20
  rw [show 4 * (1651 / 250 : ℝ) = t by norm_num [t]]
  have hTail : (1 / 20 : ℝ) < (μ (Ioi t)).toReal := four_tail_witness_of_radial hRadial
  have hCompl : μ (Ioi t) = 1 - μ (Iic t) := by
    simpa only [compl_Iic] using prob_compl_eq_one_sub (μ := μ) (measurableSet_Iic (a := t))
  have hle : μ (Iic t) ≤ 1 := by
    rw [← measure_univ (μ := μ)]
    exact measure_mono (subset_univ _)
  have hcdf : cdf μ t = (μ (Iic t)).toReal := by rw [cdf_eq_real, Measure.real]
  rw [hCompl, ENNReal.toReal_sub_of_le hle (by simp), ENNReal.toReal_one, ← hcdf] at hTail
  linarith

end ProbabilityTheory.StockYogo7943EvenWeight

#print axioms ProbabilityTheory.StockYogo7943EvenWeight.four_tail_witness_of_radial
#print axioms ProbabilityTheory.StockYogo7943EvenWeight.four_cdf_witness_of_radial

