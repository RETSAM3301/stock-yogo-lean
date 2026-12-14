import StockYogoEvenWitness
import StockYogoNC2

namespace ProbabilityTheory.StockYogo7943

open Set
open scoped NNReal

/-- Exact unconditional four-instrument tail bound at the fixed noncentrality. -/
theorem k4_fixed_tail_gt :
    (1 / 20 : ℝ) <
      (noncentralChiSquared 4 (99 / 10) (Ioi (3302 / 125))).toReal :=
  StockYogo7943EvenWeight.four_tail_witness_of_radial (NC2.lower_integral (99 / 10) 13)

/-- Exact unconditional four-instrument CDF witness on the raw statistic scale. -/
theorem k4_fixed_cdf_lt :
    cdf (noncentralChiSquared 4 (99 / 10)) (3302 / 125) < (19 / 20 : ℝ) := by
  rw [show (3302 / 125 : ℝ) = 4 * (1651 / 250) by norm_num]
  exact StockYogo7943EvenWeight.four_cdf_witness_of_radial
    (NC2.lower_integral (99 / 10) 13)

end ProbabilityTheory.StockYogo7943

#print axioms ProbabilityTheory.StockYogo7943.k4_fixed_tail_gt
#print axioms ProbabilityTheory.StockYogo7943.k4_fixed_cdf_lt

