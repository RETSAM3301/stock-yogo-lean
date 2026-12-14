import FormalConjecturesForMathlib.Probability.Distributions.NoncentralChiSquared
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Product decomposition of the pinned noncentral chi-squared distribution.
Work in a new file, with the same distribution definition as PR #7950. -/

namespace ProbabilityTheory.StockYogo7943Even

open MeasureTheory Set
open scoped NNReal

/-- Split a positive leading block from a central trailing block without changing
the pinned location of the shifted coordinate. -/
theorem noncentralChiSquared_add_central {m n : ℕ} (hm : 0 < m) (δ : ℝ≥0) :
    noncentralChiSquared (m + n) δ =
      ((noncentralChiSquared m δ).prod (noncentralChiSquared n 0)).map
        (fun z : ℝ × ℝ ↦ z.1 + z.2) := by
  let μ (i : Fin (m + n)) := gaussianReal (noncentralChiSquaredMean (m + n) δ i) 1
  let ν (i : Fin m ⊕ Fin n) := μ (finSumFinEquiv i)
  let e₁ := MeasurableEquiv.piCongrLeft (fun _ : Fin (m + n) ↦ ℝ) finSumFinEquiv
  let e₂ := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ ℝ)).symm
  have hh := ((measurePreserving_piCongrLeft μ finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm ν)).map_eq
  have hleft (i : Fin m) : ν (.inl i) =
      gaussianReal (noncentralChiSquaredMean m δ i) 1 := rfl
  have hright (i : Fin n) : ν (.inr i) = gaussianReal 0 1 := by
    simp [ν, μ, noncentralChiSquaredMean, hm.ne']
  simp_rw [hleft, hright] at hh
  have hstat (y : (Fin m → ℝ) × (Fin n → ℝ)) :
      noncentralChiSquaredStatistic (m + n) (e₁ (e₂ y)) =
        noncentralChiSquaredStatistic m y.1 + noncentralChiSquaredStatistic n y.2 := by
    have hl (i : Fin m) : e₁ (e₂ y) (Fin.castAdd n i) = y.1 i := by
      rw [← finSumFinEquiv_apply_left]
      change MeasurableEquiv.piCongrLeft (fun _ : Fin (m + n) ↦ ℝ) finSumFinEquiv
        (e₂ y) (finSumFinEquiv (.inl i)) = y.1 i
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
    have hr (i : Fin n) : e₁ (e₂ y) (Fin.natAdd m i) = y.2 i := by
      rw [← finSumFinEquiv_apply_right]
      change MeasurableEquiv.piCongrLeft (fun _ : Fin (m + n) ↦ ℝ) finSumFinEquiv
        (e₂ y) (finSumFinEquiv (.inr i)) = y.2 i
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
    unfold noncentralChiSquaredStatistic
    rw [Fin.sum_univ_add]
    simp only [hl, hr]
  have hGauss :
      Measure.map (e₁ ∘ e₂)
        ((noncentralChiSquaredGaussian m δ).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) =
          noncentralChiSquaredGaussian (m + n) δ := hh
  rw [noncentralChiSquared_zero_noncentrality n]
  change ((noncentralChiSquaredGaussian (m + n) δ).map (noncentralChiSquaredStatistic (m + n))) =
    (((noncentralChiSquaredGaussian m δ).map (noncentralChiSquaredStatistic m)).prod
      ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (noncentralChiSquaredStatistic n))).map
        (fun z : ℝ × ℝ ↦ z.1 + z.2)
  rw [← hGauss,
    Measure.map_prod_map _ _ (measurable_noncentralChiSquaredStatistic _)
      (measurable_noncentralChiSquaredStatistic _),
    Measure.map_map (measurable_noncentralChiSquaredStatistic _) (e₁.measurable.comp e₂.measurable),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext y
  exact hstat y

/-- The noncentral four-dimensional statistic is the sum of independent
shifted two-dimensional and central two-dimensional squared radii. -/
theorem noncentralChiSquared_four_eq_pair_sum (δ : ℝ≥0) :
    noncentralChiSquared 4 δ =
      ((noncentralChiSquared 2 δ).prod (noncentralChiSquared 2 0)).map
        (fun z : ℝ × ℝ ↦ z.1 + z.2) :=
  noncentralChiSquared_add_central (m := 2) (n := 2) (by decide) δ

/-- Use the verified central-two polar identity to identify the full pushed-forward
measure, not just a handful of CDF values. -/
theorem centralTwo_eq_exponential_half
    (h₂ : ∀ s : ℝ, noncentralChiSquared 2 0 (Iic s) =
      ENNReal.ofReal (1 - Real.exp (-(s / 2)))) :
    noncentralChiSquared 2 0 = expMeasure (1 / 2) := by
  have hr : 0 < (1 / 2 : ℝ) := by norm_num
  let : IsProbabilityMeasure (expMeasure (1 / 2)) := isProbabilityMeasure_expMeasure hr
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [h₂ t, ← ofReal_cdf, cdf_expMeasure_eq hr]
  by_cases ht : 0 ≤ t
  · rw [if_pos ht]
    congr 3
    ring
  · rw [if_neg ht, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero]
    have h : (0 : ℝ) ≤ -(t / 2) := by linarith
    linarith [Real.one_le_exp_iff.mpr h]

/-- Conditional lower-tail formula using only the established polar identity
for the central two-dimensional block. The shifted two-dimensional law
is the same pinned Gaussian pushforward, not a new distribution. -/
theorem noncentralChiSquared_four_cdf_lintegral
    (h₂ : ∀ s : ℝ, noncentralChiSquared 2 0 (Iic s) =
      ENNReal.ofReal (1 - Real.exp (-(s / 2))))
    (δ : ℝ≥0) (t : ℝ) :
    cdf (noncentralChiSquared 4 δ) t =
      (∫⁻ x : ℝ, ENNReal.ofReal (1 - Real.exp (-((t - x) / 2)))
        ∂(noncentralChiSquared 2 δ)).toReal := by
  let f (z : ℝ × ℝ) := z.1 + z.2
  have hf : Measurable f := by unfold f; fun_prop
  rw [cdf_eq_real, Measure.real, noncentralChiSquared_four_eq_pair_sum,
    Measure.map_apply hf measurableSet_Iic, Measure.prod_apply (hf measurableSet_Iic)]
  congr 1
  apply lintegral_congr
  intro x
  rw [← h₂ (t - x)]
  congr 1
  ext y
  change x + y ≤ t ↔ y ≤ t - x
  exact le_sub_iff_add_le'.symm

end ProbabilityTheory.StockYogo7943Even

#print axioms ProbabilityTheory.StockYogo7943Even.noncentralChiSquared_add_central
#print axioms ProbabilityTheory.StockYogo7943Even.noncentralChiSquared_four_eq_pair_sum
#print axioms ProbabilityTheory.StockYogo7943Even.centralTwo_eq_exponential_half
#print axioms ProbabilityTheory.StockYogo7943Even.noncentralChiSquared_four_cdf_lintegral

