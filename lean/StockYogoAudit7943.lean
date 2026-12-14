import StockYogoClosed7943

/-! Literal audit of the final theorem, without relying on the displayed
names of the constants `targetBias`, `targetQuantile`, or `criticalTriple`. -/

namespace InstrumentalVariables.StockYogo7943

open Set

theorem audited_stockYogo_dip_literal :
    let B : Ioo (0 : ℝ) 1 := ⟨1/5, by norm_num⟩
    let p : Ioo (0 : ℝ) 1 := ⟨19/20, by norm_num⟩
    weakInstrumentCriticalValue ⟨3, by decide⟩ B p <
      min (weakInstrumentCriticalValue ⟨2, by decide⟩ B p)
          (weakInstrumentCriticalValue ⟨4, by decide⟩ B p) :=
  stockYogoStrictDip_7943

end InstrumentalVariables.StockYogo7943

#check InstrumentalVariables.StockYogo7943.audited_stockYogo_dip_literal
#print axioms InstrumentalVariables.StockYogo7943.audited_stockYogo_dip_literal
