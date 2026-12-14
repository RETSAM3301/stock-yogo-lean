import StockYogoReductionOnVerifiedK3

/-! Final connector for the precise $k=2,3,4$ dip in #7943.

The k=3 fixed CDF bound is proved in StockYogoK3Verified.
The two even-dimensional CDF bounds below are explicit hypotheses;
this file does not assert either of them.
-/

namespace InstrumentalVariables.StockYogo7943

open ProbabilityTheory Set
open scoped NNReal

/-- Given the two fixed even-dimensional CDF witnesses, the actual
instrument-specific critical values exhibit the strict three-point dip. -/
theorem stockYogoDip_of_evenCdfWitnesses
    (h₂ : cdf (noncentralChiSquared 2 (1609 / 500)) (1651 / 125) < (19 / 20 : ℝ))
    (h₄ : cdf (noncentralChiSquared 4 (99 / 10)) (3302 / 125) < (19 / 20 : ℝ)) :
    separator < weakInstrumentCriticalValue ⟨2, by decide⟩ targetBias targetQuantile ∧
    weakInstrumentCriticalValue ⟨3, by decide⟩ targetBias targetQuantile < separator ∧
    separator < weakInstrumentCriticalValue ⟨4, by decide⟩ targetBias targetQuantile := by
  apply stockYogoDip_of_cdfWitnesses
  · simpa only [separator, targetQuantile,
      show (2 : ℝ) * (1651 / 250) = 1651 / 125 by norm_num] using h₂
  · simpa only [separator, targetQuantile,
      show (3 : ℝ) * (1651 / 250) = 4953 / 250 by norm_num] using
      ProbabilityTheory.StockYogo7943.k3_fixed_cdf_gt
  · simpa only [separator, targetQuantile,
      show (4 : ℝ) * (1651 / 250) = 3302 / 125 by norm_num] using h₄

end InstrumentalVariables.StockYogo7943

#print axioms InstrumentalVariables.StockYogo7943.stockYogoDip_of_evenCdfWitnesses
