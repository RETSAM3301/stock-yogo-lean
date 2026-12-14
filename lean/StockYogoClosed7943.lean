import StockYogoShape7943
import StockYogoNC2Witness
import StockYogoK4Fixed

/-! The unconditional three-instrument-count dip for issue #7943.

Analytic Table 1 convention of Skeels–Windmeijer, with tolerated bias
$B=1/5$, quantile level $p=19/20$, and instrument counts $k=2,3,4$.
-/

namespace InstrumentalVariables.StockYogo7943

/-- The analytic critical values at 20% tolerated bias lie on opposite sides
of the same exact separator $1651/250 = 6.604$. -/
theorem stockYogoDip_7943 :
    separator < criticalTriple 0 ∧
    criticalTriple 1 < separator ∧
    separator < criticalTriple 2 :=
  stockYogoDip_of_evenCdfWitnesses
    ProbabilityTheory.StockYogo7943.k2_fixed_cdf_lt
    ProbabilityTheory.StockYogo7943.k4_fixed_cdf_lt

/-- $c(3)$ is strictly below both $c(2)$ and $c(4)$. -/
theorem stockYogoStrictDip_7943 :
    criticalTriple 1 < min (criticalTriple 0) (criticalTriple 2) :=
  stockYogoStrictDip_of_evenCdfWitnesses
    ProbabilityTheory.StockYogo7943.k2_fixed_cdf_lt
    ProbabilityTheory.StockYogo7943.k4_fixed_cdf_lt

/-- There is no weak single peak on this ordered triple, even when the
definition permits a plateau or an endpoint peak. -/
theorem stockYogoNotWeakSinglePeak_7943 : ¬ WeakSinglePeakOnTriple criticalTriple :=
  noWeakSinglePeakOnTriple_of_strict_dip stockYogoStrictDip_7943

end InstrumentalVariables.StockYogo7943

#print InstrumentalVariables.StockYogo7943.criticalTriple
#check InstrumentalVariables.StockYogo7943.stockYogoDip_7943
#check InstrumentalVariables.StockYogo7943.stockYogoStrictDip_7943
#check InstrumentalVariables.StockYogo7943.stockYogoNotWeakSinglePeak_7943
#print axioms InstrumentalVariables.StockYogo7943.stockYogoDip_7943
#print axioms InstrumentalVariables.StockYogo7943.stockYogoStrictDip_7943
#print axioms InstrumentalVariables.StockYogo7943.stockYogoNotWeakSinglePeak_7943
