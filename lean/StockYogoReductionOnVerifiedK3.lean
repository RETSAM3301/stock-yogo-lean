import StockYogoK3Verified
import Mathlib.Tactic.NormNum

/-! The exact #7943 dip reduces to three CDF values at fixed rational parameters. -/

namespace InstrumentalVariables.StockYogo7943

open Set ProbabilityTheory
open scoped NNReal

noncomputable def targetQuantile : Ioo (0 : ℝ) 1 := ⟨19 / 20, by norm_num⟩
noncomputable def separator : ℝ := 1651 / 250

/-- The three fixed noncentral chi-squared CDF comparisons are the only
remaining premises in this reduction. They are not proved by this file. -/
theorem stockYogoDip_of_cdfWitnesses
    (h₂ : cdf (noncentralChiSquared 2 (1609 / 500)) (2 * separator) < targetQuantile.1)
    (h₃ : targetQuantile.1 < cdf (noncentralChiSquared 3 (784 / 125)) (3 * separator))
    (h₄ : cdf (noncentralChiSquared 4 (99 / 10)) (4 * separator) < targetQuantile.1) :
    separator < weakInstrumentCriticalValue ⟨2, by decide⟩ targetBias targetQuantile ∧
    weakInstrumentCriticalValue ⟨3, by decide⟩ targetBias targetQuantile < separator ∧
    separator < weakInstrumentCriticalValue ⟨4, by decide⟩ targetBias targetQuantile := by
  have h₂' : (1609 / 500 : ℝ≥0) ≤ concentrationParameter ⟨2, by decide⟩ targetBias := by
    exact_mod_cast two_concentration_gt.le
  have h₃' : concentrationParameter ⟨3, by decide⟩ targetBias ≤ (784 / 125 : ℝ≥0) := by
    exact_mod_cast three_concentration_lt.le
  have h₄' : (99 / 10 : ℝ≥0) ≤ concentrationParameter ⟨4, by decide⟩ targetBias := by
    exact_mod_cast four_concentration_gt.le
  refine ⟨threshold_lt_critical_of_cdf_lt _ _ _ _ ?_, critical_lt_threshold_of_lt_cdf _ _ _ _ ?_,
    threshold_lt_critical_of_cdf_lt _ _ _ _ ?_⟩
  · exact (ProbabilityTheory.StockYogo7943.noncentralChiSquared_cdf_antitone 2 _ h₂').trans_lt h₂
  · exact h₃.trans_le (ProbabilityTheory.StockYogo7943.noncentralChiSquared_cdf_antitone 3 _ h₃')
  · exact (ProbabilityTheory.StockYogo7943.noncentralChiSquared_cdf_antitone 4 _ h₄').trans_lt h₄

end InstrumentalVariables.StockYogo7943

#print axioms InstrumentalVariables.StockYogo7943.stockYogoDip_of_cdfWitnesses
