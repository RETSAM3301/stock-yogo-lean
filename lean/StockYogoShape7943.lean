import StockYogoFinal7943

/-! Shape consequences on the three instrument counts k = 2, 3 and 4 only. -/

namespace InstrumentalVariables.StockYogo7943

open ProbabilityTheory Set
open scoped NNReal

/-- Entry i of the triple corresponds to instrument count k = i + 2.
The analytic convention is tolerated bias 1/5 and quantile level 19/20. -/
noncomputable def criticalTriple (i : Fin 3) : ℝ :=
  weakInstrumentCriticalValue ⟨i.val + 2, by omega⟩ targetBias targetQuantile

/-- A weak single peak on an ordered triple allows a plateau and an endpoint
peak: nondecreasing up to the peak and nonincreasing after it. -/
def WeakSinglePeakOnTriple (c : Fin 3 → ℝ) : Prop :=
  ∃ p : Fin 3,
    (∀ i j : Fin 3, i ≤ j → j ≤ p → c i ≤ c j) ∧
      (∀ i j : Fin 3, p ≤ i → i ≤ j → c j ≤ c i)

theorem noWeakSinglePeakOnTriple_of_strict_dip {c : Fin 3 → ℝ}
    (h : c 1 < min (c 0) (c 2)) : ¬ WeakSinglePeakOnTriple c := by
  have h₀ : ¬ c 0 ≤ c 1 := not_le_of_gt (h.trans_le (min_le_left _ _))
  have h₂ : ¬ c 2 ≤ c 1 := not_le_of_gt (h.trans_le (min_le_right _ _))
  rintro ⟨p, hp₁, hp₂⟩
  by_cases hp : (1 : Fin 3) ≤ p
  · exact h₀ (hp₁ 0 1 (by decide) hp)
  · exact h₂ (hp₂ 1 2 (le_of_lt (lt_of_not_ge hp)) (by decide))

/-- This shape implication uses the k=3 result, but the two even witnesses
are still explicit premises. -/
theorem stockYogoStrictDip_of_evenCdfWitnesses
    (h₂ : cdf (noncentralChiSquared 2 (1609 / 500)) (1651 / 125) < (19 / 20 : ℝ))
    (h₄ : cdf (noncentralChiSquared 4 (99 / 10)) (3302 / 125) < (19 / 20 : ℝ)) :
    criticalTriple 1 < min (criticalTriple 0) (criticalTriple 2) := by
  obtain ⟨h2, h3, h4⟩ := stockYogoDip_of_evenCdfWitnesses h₂ h₄
  exact lt_min (h3.trans h2) (h3.trans h4)

end InstrumentalVariables.StockYogo7943

#print axioms InstrumentalVariables.StockYogo7943.noWeakSinglePeakOnTriple_of_strict_dip
#print axioms InstrumentalVariables.StockYogo7943.stockYogoStrictDip_of_evenCdfWitnesses
