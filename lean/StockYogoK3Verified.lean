import FormalConjecturesForMathlib.Probability.Distributions.NoncentralChiSquared
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.NormNum
import FormalConjecturesForMathlib.Statistics.InstrumentalVariables.RelativeBias
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic




/-! Conditioning on the shifted coordinate in the three-dimensional case. -/

namespace ProbabilityTheory.StockYogo7943

open MeasureTheory Set
open scoped NNReal

/-- The exact prerequisite: the lower-tail formula of the square of the
radius of two independent central standard Gaussians. -/
def CentralTwoTailFormula : Prop :=
  ∀ s : ℝ, noncentralChiSquared 2 0 (Iic s) =
    ENNReal.ofReal (1 - Real.exp (-(s / 2)))

/-- Given the central two-dimensional lower-tail formula, the noncentral
three-dimensional CDF is the stated finite one-dimensional integral.
This lemma does not assert the prerequisite formula. -/
theorem noncentralChiSquared_three_cdf_eq_integral (h₂ : CentralTwoTailFormula)
    (δ : ℝ≥0) (t : ℝ) (ht : 0 ≤ t) :
    cdf (noncentralChiSquared 3 δ) t =
      ∫ x in Icc (-Real.sqrt t) (Real.sqrt t),
        gaussianPDFReal (Real.sqrt δ) 1 x * (1 - Real.exp (-((t - x ^ 2) / 2))) := by
  let f (z : ℝ × (Fin 2 → ℝ)) := z.1 ^ 2 + noncentralChiSquaredStatistic 2 z.2
  let w (x : ℝ) := 1 - Real.exp (-((t - x ^ 2) / 2))
  let g := gaussianPDFReal (Real.sqrt δ) 1
  let S := Icc (-Real.sqrt t) (Real.sqrt t)
  have hm : Measurable f := by unfold f; fun_prop
  have hs (x : ℝ) :
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)
        ((fun y : Fin 2 → ℝ ↦ (x, y)) ⁻¹' (f ⁻¹' Iic t)) =
        ENNReal.ofReal (w x) := by
    rw [← h₂ (t - x ^ 2), noncentralChiSquared_zero_noncentrality,
      Measure.map_apply (measurable_noncentralChiSquaredStatistic 2) measurableSet_Iic]
    apply congrArg (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)
    ext y
    change x ^ (2 : ℕ) + noncentralChiSquaredStatistic 2 y ≤ t ↔
      noncentralChiSquaredStatistic 2 y ≤ t - x ^ (2 : ℕ)
    exact le_sub_iff_add_le'.symm
  rw [cdf_eq_real, Measure.real, show (3 : ℕ) = 2 + 1 by rfl,
    noncentralChiSquared_succ, Measure.map_apply hm measurableSet_Iic,
    Measure.prod_apply (measurableSet_Iic.preimage hm)]
  simp_rw [hs]
  have hg₀ : ∀ x, 0 ≤ g x := gaussianPDFReal_nonneg _ _
  have hgm : Measurable g := measurable_gaussianPDFReal _ _
  have hwm : Measurable w := by unfold w; fun_prop
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hwm.ennreal_ofReal]
  have hmul (x : ℝ) : gaussianPDF (Real.sqrt δ) 1 x * ENNReal.ofReal (w x) =
      ENNReal.ofReal (g x * w x) := (ENNReal.ofReal_mul (hg₀ x)).symm
  simp_rw [Pi.mul_apply, hmul]
  have hS (x : ℝ) : x ∈ S ↔ x ^ (2 : ℕ) ≤ t := by
    change (-Real.sqrt t ≤ x ∧ x ≤ Real.sqrt t) ↔ x ^ (2 : ℕ) ≤ t
    rw [← abs_le, ← abs_of_nonneg (Real.sqrt_nonneg t), ← sq_le_sq, Real.sq_sqrt ht]
  have hinside : ∀ x ∈ S, 0 ≤ w x := by
    intro x hx
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [(hS x).mp hx]))
  have hcut : (fun x : ℝ ↦ ENNReal.ofReal (g x * w x)) =
      S.indicator (fun x ↦ ENNReal.ofReal (g x * w x)) := by
    funext x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, ENNReal.ofReal_eq_zero]
      apply mul_nonpos_of_nonneg_of_nonpos (hg₀ x)
      have hh : t ≤ x ^ (2 : ℕ) := le_of_lt (lt_of_not_ge (mt (hS x).mpr hx))
      exact sub_nonpos.mpr (Real.one_le_exp_iff.mpr (by linarith))
  rw [hcut, lintegral_indicator (show MeasurableSet S from measurableSet_Icc)]
  change (∫⁻ x in S, ENNReal.ofReal (g x * w x)).toReal = ∫ x in S, g x * w x
  symm
  apply integral_eq_lintegral_of_nonneg_ae
  · exact (ae_restrict_iff' (show MeasurableSet S from measurableSet_Icc)).2
      (ae_of_all _ fun x hx ↦ mul_nonneg (hg₀ x) (hinside x hx))
  · exact (hgm.mul hwm).aestronglyMeasurable

/-- Move the pinned central law from Fin 2 to the Gaussian measure on the plane. -/
theorem centralTwo_eq_gaussianProd_map :
    noncentralChiSquared 2 0 =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2) := by
  rw [noncentralChiSquared_zero_noncentrality,
    ← (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq,
    Measure.map_map (by fun_prop) MeasurableEquiv.finTwoArrow.measurable]
  congr 1
  funext z
  rw [noncentralChiSquaredStatistic, Fin.sum_univ_two]
  rfl

/-- The real joint density of two independent standard Gaussian coordinates
is the radial function exp(-(x²+y²)/2)/(2π). -/
theorem standardGaussianPair_density (z : ℝ × ℝ) :
    gaussianPDFReal 0 1 z.1 * gaussianPDFReal 0 1 z.2 =
      Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / 2) / (2 * Real.pi) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have hp : 0 ≤ (2 * Real.pi) := by positivity
  calc
    _ = ((Real.sqrt (2 * Real.pi)) ^ (2 : ℕ))⁻¹ *
        (Real.exp (-(z.1 ^ 2) / 2) * Real.exp (-(z.2 ^ 2) / 2)) := by
      rw [← inv_pow]
      ring
    _ = _ := by
      rw [Real.sq_sqrt hp, ← Real.exp_add]
      rw [show -(z.1 ^ 2) / 2 + -(z.2 ^ 2) / 2 = -(z.1 ^ 2 + z.2 ^ 2) / 2 by ring]
      simp [div_eq_mul_inv, mul_comm]

/-- The remaining central two-dimensional computation is a Gaussian disk
integral, with exactly the radial density from this pinned law. -/
theorem centralTwo_Iic_eq_disk_lintegral (s : ℝ) :
    noncentralChiSquared 2 0 (Iic s) =
      ∫⁻ z : ℝ × ℝ in {z | z.1 ^ 2 + z.2 ^ 2 ≤ s},
        ENNReal.ofReal (Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / 2) / (2 * Real.pi)) := by
  let f (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + z.2 ^ 2
  have hf : Measurable f := by unfold f; fun_prop
  have hf' : MeasurableSet (f ⁻¹' Iic s) := measurableSet_Iic.preimage hf
  rw [centralTwo_eq_gaussianProd_map, Measure.map_apply hf measurableSet_Iic,
    gaussianReal_of_var_ne_zero _ one_ne_zero,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    withDensity_apply _ hf']
  change (∫⁻ z : ℝ × ℝ in {z | z.1 ^ 2 + z.2 ^ 2 ≤ s},
      gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) = _
  apply lintegral_congr
  intro z
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    standardGaussianPair_density]

theorem centralTwoTailFormula_holds : CentralTwoTailFormula := by
  intro s
  rw [centralTwo_Iic_eq_disk_lintegral]
  let D : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 ≤ s}
  let F (z : ℝ × ℝ) := Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / 2) / (2 * Real.pi)
  change (∫⁻ z in D, ENNReal.ofReal (F z)) = _
  by_cases hs : 0 ≤ s
  · have hD : MeasurableSet D := by
      exact measurableSet_le (by fun_prop) measurable_const
    have hF : Integrable F volume := by
      unfold F
      simp_rw [← standardGaussianPair_density]
      exact (integrable_gaussianPDFReal 0 1).mul_prod (integrable_gaussianPDFReal 0 1)
    have hF₀ : ∀ z, 0 ≤ F z := by
      intro z
      unfold F
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hF.integrableOn (ae_of_all _ hF₀)]
    congr 1
    rw [← integral_indicator hD, ← integral_comp_polarCoord_symm]
    let rF (r : ℝ) := r * Real.exp (-(r ^ 2) / 2)
    let q (r : ℝ) := (Iic (Real.sqrt s)).indicator (fun r ↦ rF r / (2 * Real.pi)) r
    change (∫ z in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      z.1 • D.indicator F (polarCoord.symm z)) = _
    have hPolar (z : ℝ × ℝ) :
        (polarCoord.symm z).1 ^ 2 + (polarCoord.symm z).2 ^ 2 = z.1 ^ 2 := by
      change (z.1 * Real.cos z.2)^2 + (z.1 * Real.sin z.2)^2 = z.1 ^ 2
      calc
        _ = z.1^2 * (Real.cos z.2 ^ 2 + Real.sin z.2 ^ 2) := by ring
        _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hRadial (z : ℝ × ℝ) (hz : z ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) :
        z.1 • D.indicator F (polarCoord.symm z) = q z.1 * (1 : ℝ) := by
      have hr : 0 ≤ z.1 := hz.1.le
      have hmem : polarCoord.symm z ∈ D ↔ z.1 ∈ Iic (Real.sqrt s) := by
        change (polarCoord.symm z).1 ^ 2 + (polarCoord.symm z).2 ^ 2 ≤ s ↔ z.1 ≤ Real.sqrt s
        rw [hPolar, ← sq_le_sq₀ hr (Real.sqrt_nonneg s), Real.sq_sqrt hs]
      rcases em (z.1 ∈ Iic (Real.sqrt s)) with h | h
      · rw [indicator_of_mem (hmem.mpr h), mul_one]
        simp only [q, indicator_of_mem h, smul_eq_mul, F, rF, hPolar, mul_div_assoc]
      · rw [indicator_of_notMem (mt hmem.mp h), smul_zero, mul_one]
        exact (indicator_of_notMem h _).symm
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hRadial,
      Measure.volume_eq_prod,
      setIntegral_prod_mul q (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0) (Ioo (-Real.pi) Real.pi)]
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_nonneg]),
      smul_eq_mul, mul_one]
    have hrad :
        (∫ r in (0 : ℝ)..Real.sqrt s, rF r) = 1 - Real.exp (-(s / 2)) := by
      have hDer (r : ℝ) :
          HasDerivAt (fun x : ℝ ↦ -Real.exp (-(x ^ 2) / 2)) (rF r) r := by
        have hinner : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / 2) (-r) r := by
          have hi : HasDerivAt (fun x : ℝ ↦ x) 1 r := hasDerivAt_id r
          have hx : HasDerivAt (fun x : ℝ ↦ x * x) (r + r) r := by
            have hfun : ((fun x : ℝ ↦ x) * (fun x : ℝ ↦ x)) = (fun x ↦ x * x) := by
              funext x
              exact Pi.mul_apply _ _ x
            have hm := hi.mul hi
            rw [hfun] at hm
            simpa only [one_mul, mul_one] using hm
          have he : (fun x : ℝ ↦ -(x ^ 2) / 2) =
              (fun x : ℝ ↦ (-(fun y : ℝ ↦ y * y)) x / 2) := by
            funext x
            simp only [Pi.neg_apply, pow_two]
          rw [he, show -r = -(r + r) / 2 by ring]
          exact hx.neg.div_const 2
        change HasDerivAt (-(fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2))) (rF r) r
        simpa [rF, mul_comm] using hinner.exp.neg
      have hc : Continuous rF := by unfold rF; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hDer r)
        (hc.intervalIntegrable _ _), Real.sq_sqrt hs]
      simp <;> ring_nf
    have hq : (∫ r in Ioi (0 : ℝ), q r) =
        (∫ r in (0 : ℝ)..Real.sqrt s, rF r) / (2 * Real.pi) := by
      dsimp only [q]
      rw [setIntegral_indicator measurableSet_Iic, show Ioi (0 : ℝ) ∩ Iic (Real.sqrt s) = Ioc 0 (Real.sqrt s) from rfl,
        ← intervalIntegral.integral_of_le (Real.sqrt_nonneg s), intervalIntegral.integral_div]
    rw [hq, hrad]
    field_simp [Real.pi_ne_zero]
    ring
  · have hD : D = ∅ := by
      ext z
      change z.1 ^ (2 : ℕ) + z.2 ^ (2 : ℕ) ≤ s ↔ z ∈ (∅ : Set (ℝ × ℝ))
      simp only [mem_empty_iff_false, iff_false]
      linarith [sq_nonneg z.1, sq_nonneg z.2]
    rw [hD, Measure.restrict_empty, lintegral_zero_measure]
    symm
    apply ENNReal.ofReal_eq_zero.mpr
    exact sub_nonpos.mpr (Real.one_le_exp_iff.mpr (by linarith [lt_of_not_ge hs]))

/-- The finite integral formula for the three-dimensional CDF without any
unproved probabilistic premise. -/
theorem noncentralChiSquared_three_cdf_eq_integral_unconditional (δ : ℝ≥0) (t : ℝ)
    (ht : 0 ≤ t) :
    cdf (noncentralChiSquared 3 δ) t =
      ∫ x in Icc (-Real.sqrt t) (Real.sqrt t),
        gaussianPDFReal (Real.sqrt δ) 1 x * (1 - Real.exp (-((t - x ^ 2) / 2))) :=
  noncentralChiSquared_three_cdf_eq_integral centralTwoTailFormula_holds δ t ht

end ProbabilityTheory.StockYogo7943

#print axioms ProbabilityTheory.StockYogo7943.noncentralChiSquared_three_cdf_eq_integral
#print axioms ProbabilityTheory.StockYogo7943.centralTwo_eq_gaussianProd_map
#print axioms ProbabilityTheory.StockYogo7943.standardGaussianPair_density
#print axioms ProbabilityTheory.StockYogo7943.centralTwo_Iic_eq_disk_lintegral
#print axioms ProbabilityTheory.StockYogo7943.centralTwoTailFormula_holds
#print axioms ProbabilityTheory.StockYogo7943.noncentralChiSquared_three_cdf_eq_integral_unconditional

namespace ProbabilityTheory.StockYogo7943

open MeasureTheory Set
open scoped NNReal

noncomputable def normalIntervalMass (a b : ℝ) : ℝ :=
  ∫ x in a..b, gaussianPDFReal 0 1 x

noncomputable def exponentialCorrection (m r : ℝ) : ℝ :=
  Real.exp (-(r ^ 2 + m ^ 2) / 2) / (Real.sqrt (2 * Real.pi) * m) *
    (Real.exp (m * r) - Real.exp (-(m * r)))

theorem noncentralChiSquared_three_cdf_factorization (δ : ℝ≥0) (t : ℝ)
    (hδ : 0 < δ) (ht : 0 ≤ t) :
    let m := Real.sqrt δ
    let r := Real.sqrt t
    cdf (noncentralChiSquared 3 δ) t =
      normalIntervalMass (-r - m) (r - m) - exponentialCorrection m r := by
  let m := Real.sqrt (δ : ℝ)
  let r := Real.sqrt t
  let S := Real.sqrt (2 * Real.pi)
  let p := gaussianPDFReal m 1
  let q (x : ℝ) := Real.exp (-((t - x ^ 2) / 2))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hm : 0 < m := Real.sqrt_pos.2 (by exact_mod_cast hδ)
  have hr₂ : r ^ 2 = t := Real.sq_sqrt ht
  have hSq (x : ℝ) : p x * q x = (Real.exp (-(r ^ 2 + m ^ 2) / 2) / S) * Real.exp (m * x) := by
    unfold p q gaussianPDFReal
    simp only [NNReal.coe_one, mul_one]
    rw [mul_assoc, ← Real.exp_add]
    rw [show -(x - m) ^ 2 / 2 + -((t - x ^ 2) / 2) =
      -(r ^ 2 + m ^ 2) / 2 + m * x by rw [hr₂]; ring, Real.exp_add]
    unfold S
    ring
  have htrans (x : ℝ) : p x = gaussianPDFReal 0 1 (x - m) := by
    simpa [p] using (gaussianPDFReal_sub (μ := 0) (v := 1) x m).symm
  have hp : Continuous p := by unfold p gaussianPDFReal; fun_prop
  have hq : Continuous q := by unfold q; fun_prop
  have hexp : (∫ x in -r..r, Real.exp (m * x)) =
      (Real.exp (m * r) - Real.exp (-(m * r))) / m := by
    have hDiff (x : ℝ) : HasDerivAt (fun y : ℝ ↦ Real.exp (m * y) / m)
        (Real.exp (m * x)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ m * y) m x := by
        simpa using (hasDerivAt_id x).const_mul m
      simpa [hm.ne'] using hlin.exp.div_const m
    have hc : Continuous (fun x : ℝ ↦ Real.exp (m * x)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hDiff x)
      (hc.intervalIntegrable _ _), ← sub_div, mul_neg]
  rw [noncentralChiSquared_three_cdf_eq_integral_unconditional δ t ht,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  change (∫ x in -r..r, p x * (1 - q x)) =
    normalIntervalMass (-r - m) (r - m) - exponentialCorrection m r
  simp_rw [mul_sub, mul_one]
  have hIntegrable : IntervalIntegrable (fun x ↦ p x * q x) volume (-r) r :=
    (hp.mul hq).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hp.intervalIntegrable _ _) hIntegrable]
  simp_rw [hSq, htrans]
  rw [intervalIntegral.integral_comp_sub_right, intervalIntegral.integral_const_mul, hexp]
  unfold normalIntervalMass exponentialCorrection
  unfold S
  ring

/-- Dropping a nonnegative term gives the one-sided correction bound. -/
theorem exponentialCorrection_le (m r : ℝ) (hm : 0 < m) :
    exponentialCorrection m r ≤
      Real.exp (-((r - m) ^ 2) / 2) / (Real.sqrt (2 * Real.pi) * m) := by
  unfold exponentialCorrection
  have h₀ : 0 ≤ Real.exp (-(r ^ 2 + m ^ 2) / 2) / (Real.sqrt (2 * Real.pi) * m) := by
    positivity
  calc
    _ ≤ (Real.exp (-(r ^ 2 + m ^ 2) / 2) / (Real.sqrt (2 * Real.pi) * m)) *
          Real.exp (m * r) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_nonneg _)) h₀
    _ = _ := by
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      congr 2
      ring

end ProbabilityTheory.StockYogo7943

#print axioms ProbabilityTheory.StockYogo7943.noncentralChiSquared_three_cdf_factorization
#print axioms ProbabilityTheory.StockYogo7943.exponentialCorrection_le

namespace ProbabilityTheory.StockYogo7943

theorem k3_fixed_normalizer :
    (5 / 2 : ℝ) < Real.sqrt (2 * Real.pi) ∧
    Real.sqrt (2 * Real.pi) < (1567 / 625 : ℝ) := by
  exact ⟨(Real.lt_sqrt (by norm_num)).2 (by linarith only [Real.pi_gt_d2]),
    (Real.sqrt_lt (by positivity) (by norm_num)).2 (by linarith only [Real.pi_lt_d4])⟩

theorem k3_fixed_correction_lt :
    exponentialCorrection (Real.sqrt (784 / 125)) (Real.sqrt (4953 / 250)) <
      (12011 / 500000 : ℝ) := by
  let m := Real.sqrt (784 / 125 : ℝ)
  let r := Real.sqrt (4953 / 250 : ℝ)
  let S := Real.sqrt (2 * Real.pi)
  let a : ℝ := 9733 / 5000
  have hm₀ : (313 / 125 : ℝ) < m :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hm : 0 < m := by linarith only [hm₀]
  have hm₁ : m < (25044 / 10000 : ℝ) :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hr : (445106 / 100000 : ℝ) < r :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have ha : a < r - m := by dsimp [a]; linarith only [hr, hm₁]
  have ha₀ : 0 ≤ a := by norm_num [a]
  have ha₂ : a ^ 2 < (r - m) ^ 2 := (sq_lt_sq₀ ha₀ (by linarith only [ha, ha₀])).2 ha
  have hE : (133 / 20 : ℝ) < Real.exp (a ^ 2 / 2) := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (x := a ^ 2 / 2) (by positivity) 13)
    norm_num [Finset.sum_range_succ, Nat.factorial, a]
  have hnum : Real.exp (-((r - m) ^ 2) / 2) < (20 / 133 : ℝ) := by
    trans Real.exp (-(a ^ 2 / 2))
    · apply Real.exp_lt_exp.mpr
      rw [neg_div]
      exact neg_lt_neg (div_lt_div_of_pos_right ha₂ (by norm_num))
    · rw [Real.exp_neg, ← one_div, show (20 / 133 : ℝ) = 1 / (133 / 20) by norm_num]
      exact div_lt_div_of_pos_left zero_lt_one (by norm_num) hE
  have hS : (5 / 2 : ℝ) < S := k3_fixed_normalizer.1
  have hden : (5 / 2 : ℝ) * (313 / 125) ≤ S * m := by
    gcongr
  calc
    _ ≤ Real.exp (-((r - m) ^ 2) / 2) / (S * m) := exponentialCorrection_le m r hm
    _ < (20 / 133 : ℝ) / (S * m) :=
      div_lt_div_of_pos_right hnum (by positivity)
    _ ≤ (20 / 133 : ℝ) / ((5 / 2) * (313 / 125)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    _ < _ := by norm_num

/-- After the exact factorization and correction bound, the only remaining
input for the fixed k=3 CDF comparison is a central normal interval bound. -/
theorem k3_fixed_cdf_gt_of_normal_mass
    (h : (487049 / 500000 : ℝ) <
      normalIntervalMass
        (-Real.sqrt (4953 / 250) - Real.sqrt (784 / 125))
        (Real.sqrt (4953 / 250) - Real.sqrt (784 / 125))) :
    (19 / 20 : ℝ) < cdf (noncentralChiSquared 3 (784 / 125)) (4953 / 250) := by
  rw [noncentralChiSquared_three_cdf_factorization _ _ (by norm_num) (by norm_num)]
  push_cast
  linarith only [h, k3_fixed_correction_lt]

end ProbabilityTheory.StockYogo7943

#print axioms ProbabilityTheory.StockYogo7943.k3_fixed_normalizer
#print axioms ProbabilityTheory.StockYogo7943.k3_fixed_correction_lt
#print axioms ProbabilityTheory.StockYogo7943.k3_fixed_cdf_gt_of_normal_mass

namespace ProbabilityTheory.StockYogo7943

open MeasureTheory Set

private lemma standardNormal_Iic_neg (c : ℝ) :
    (∫ x in Iic (-c), gaussianPDFReal 0 1 x) =
      ∫ x in Ioi c, gaussianPDFReal 0 1 x := by
  calc
    _ = ∫ x in Iic (-c), gaussianPDFReal 0 1 (-x) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by simp only [gaussianPDFReal, sub_zero, neg_sq]
    _ = _ := by rw [integral_comp_neg_Iic, neg_neg]

theorem standardNormal_half_mass :
    (∫ x in Iic (0 : ℝ), gaussianPDFReal 0 1 x) = 1 / 2 := by
  have h := standardNormal_Iic_neg 0
  simp only [neg_zero] at h
  have hi := integrable_gaussianPDFReal 0 1
  have htotal := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hi.integrableOn hi.integrableOn
  rw [integral_gaussianPDFReal_eq_one 0 one_ne_zero, ← h] at htotal
  linarith only [htotal]

/-- Two independent one-dimensional Gaussian estimates suffice to finish
the fixed k=3 CDF inequality. No noncentral integration remains. -/
theorem k3_fixed_cdf_gt_of_standardNormal_estimates
    (hTail : (∫ x in Ioi (6 : ℝ), gaussianPDFReal 0 1 x) < 1 / 1000000)
    (hLocal : (474099 / 1000000 : ℝ) <
      normalIntervalMass 0 (9733 / 5000)) :
    (19 / 20 : ℝ) < cdf (noncentralChiSquared 3 (784 / 125)) (4953 / 250) := by
  apply k3_fixed_cdf_gt_of_normal_mass
  let m := Real.sqrt (784 / 125 : ℝ)
  let r := Real.sqrt (4953 / 250 : ℝ)
  let a : ℝ := 9733 / 5000
  have hm₀ : (313 / 125 : ℝ) < m :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hm₁ : m < (25044 / 10000 : ℝ) :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hr : (445106 / 100000 : ℝ) < r :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have ha : a ≤ r - m := by dsimp [a]; linarith only [hr, hm₁]
  have hleft : -r - m ≤ -6 := by linarith only [hr, hm₀]
  have hi := integrable_gaussianPDFReal 0 1
  have hseg :
      normalIntervalMass (-6) 0 + normalIntervalMass 0 a = normalIntervalMass (-6) a :=
    intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable
  have hn :
      normalIntervalMass (-6) a ≤ normalIntervalMass (-r - m) (r - m) :=
    intervalIntegral.integral_mono_interval hleft (by norm_num [a]) ha
      (ae_of_all _ (gaussianPDFReal_nonneg 0 1)) hi.intervalIntegrable
  have hsub : ((∫ x in Iic (0 : ℝ), gaussianPDFReal 0 1 x) -
      ∫ x in Iic (-6 : ℝ), gaussianPDFReal 0 1 x) =
      normalIntervalMass (-6) 0 :=
    intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn
  rw [standardNormal_half_mass, standardNormal_Iic_neg] at hsub
  change (487049 / 500000 : ℝ) < normalIntervalMass (-r - m) (r - m)
  linarith only [hn, hseg, hsub, hTail, hLocal]

end ProbabilityTheory.StockYogo7943

#print axioms ProbabilityTheory.StockYogo7943.standardNormal_half_mass
#print axioms ProbabilityTheory.StockYogo7943.k3_fixed_cdf_gt_of_standardNormal_estimates

namespace ProbabilityTheory.StockYogo7943

open Set Filter MeasureTheory
open scoped Topology

private lemma hasDerivAt_neg_gaussianCore (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -Real.exp (-(x ^ 2) / 2))
      (r * Real.exp (-(r ^ 2) / 2)) r := by
  have hinner : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / 2) (-r) r := by
    have hi : HasDerivAt (fun x : ℝ ↦ x) 1 r := hasDerivAt_id r
    have hx : HasDerivAt (fun x : ℝ ↦ x * x) (r + r) r := by
      have hfun : ((fun x : ℝ ↦ x) * (fun x : ℝ ↦ x)) = (fun x ↦ x * x) := by
        funext x
        exact Pi.mul_apply _ _ x
      have hm := hi.mul hi
      rw [hfun] at hm
      simpa only [one_mul, mul_one] using hm
    have he : (fun x : ℝ ↦ -(x ^ 2) / 2) =
        (fun x : ℝ ↦ (-(fun y : ℝ ↦ y * y)) x / 2) := by
      funext x
      simp only [Pi.neg_apply, pow_two]
    rw [he, show -r = -(r + r) / 2 by ring]
    exact hx.neg.div_const 2
  change HasDerivAt (-(fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2))) _ r
  simpa [mul_comm] using hinner.exp.neg

theorem k3_standardNormal_tail_lt :
    (∫ x in Ioi (6 : ℝ), gaussianPDFReal 0 1 x) < 1 / 1000000 := by
  let S := Real.sqrt (2 * Real.pi)
  let g (x : ℝ) := x * Real.exp (-(x ^ 2) / 2)
  have ht : Tendsto (fun x : ℝ ↦ x ^ 2 / 2) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    change x ≤ x ^ 2 / 2
    nlinarith only [mul_nonneg (show 0 ≤ x by linarith only [hx]) (sub_nonneg.mpr hx)]
  have hTo : Tendsto (fun x : ℝ ↦ -Real.exp (-(x ^ 2) / 2)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).neg
    simpa only [neg_zero, Function.comp_def, neg_div] using h
  have hp : ∀ x ∈ Ioi (6 : ℝ), 0 ≤ g x := by
    intro x hx
    change 6 < x at hx
    unfold g
    positivity
  have hder (x : ℝ) (_ : x ∈ Ici (6 : ℝ)) := hasDerivAt_neg_gaussianCore x
  have hg : IntegrableOn g (Ioi (6 : ℝ)) := integrableOn_Ioi_deriv_of_nonneg' hder hp hTo
  have heval : (∫ x in Ioi (6 : ℝ), g x) = Real.exp (-18) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hder hp hTo]
    norm_num
  have hS : (5 / 2 : ℝ) < S :=
    (Real.lt_sqrt (by norm_num)).2 (by linarith only [Real.pi_gt_d2])
  have hs : 0 < S := by linarith only [hS]
  have hpnt (x : ℝ) (hx : x ∈ Ioi (6 : ℝ)) :
      gaussianPDFReal 0 1 x ≤ g x / (6 * S) := by
    have hx' : (6 : ℝ) ≤ x := hx.le
    have hxmul : Real.exp (-(x ^ 2) / 2) ≤ (x / 6) * Real.exp (-(x ^ 2) / 2) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ x / 6 by linarith only [hx']) (Real.exp_nonneg _)
    calc
      _ = Real.exp (-(x ^ 2) / 2) / S := by
        simp [gaussianPDFReal, S, div_eq_inv_mul]
      _ ≤ ((x / 6) * Real.exp (-(x ^ 2) / 2)) / S := div_le_div_of_nonneg_right hxmul hs.le
      _ = _ := by unfold g; ring
  have hMills : (∫ x in Ioi (6 : ℝ), gaussianPDFReal 0 1 x) ≤ Real.exp (-18) / (6 * S) := by
    have hh := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (hg.div_const (6 * S)) measurableSet_Ioi hpnt
    rw [integral_div, heval] at hh
    exact hh
  have hE : (1000000 / 15 : ℝ) < Real.exp 18 := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (x := (18 : ℝ)) (by norm_num) 13)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hsmall : Real.exp (-18) < (15 / 1000000 : ℝ) := by
    rw [Real.exp_neg, ← one_div, show (15/1000000 : ℝ) = 1 / (1000000/15) by norm_num]
    exact div_lt_div_of_pos_left zero_lt_one (by norm_num) hE
  refine hMills.trans_lt ?_
  rw [div_lt_iff₀ (by positivity)]
  linarith only [hsmall, hS]

end ProbabilityTheory.StockYogo7943

#print axioms ProbabilityTheory.StockYogo7943.k3_standardNormal_tail_lt
namespace ProbabilityTheory.StockYogo7943

open MeasureTheory Set

/-- With the already verified upper-tail estimate, the only remaining
premise is the short integral of the standard normal density. -/
theorem k3_fixed_cdf_gt_of_short_normal_integral
    (h : (474099 / 1000000 : ℝ) <
      ∫ x in (0 : ℝ)..(9733 / 5000), gaussianPDFReal 0 1 x) :
    (19 / 20 : ℝ) < cdf (noncentralChiSquared 3 (784 / 125)) (4953 / 250) :=
  k3_fixed_cdf_gt_of_standardNormal_estimates k3_standardNormal_tail_lt h

end ProbabilityTheory.StockYogo7943

#print axioms ProbabilityTheory.StockYogo7943.k3_fixed_cdf_gt_of_short_normal_integral


/-!
# Checked reductions for the Stock–Yogo dip (issue #7943)
Uses the exact analytic relative bias and critical value API in PR #7954,
at commit b6a4cd14fbab1afb417777c9b97e02620a64f2ed (stacked on PR #7950).
This file establishes three real concentration bounds and quantile comparisons,
not the noncentral chi-squared CDF inequalities themselves.
-/

namespace InstrumentalVariables.StockYogo7943

open Set ProbabilityTheory MeasureTheory
open scoped NNReal

private lemma exp_half_witness_lt :
    Real.exp (1609 / 2000 : ℝ) < (559 / 250 : ℝ) := by
  refine (Real.exp_bound' (x := (1609 / 2000 : ℝ)) (by norm_num) (by norm_num)
    (n := 6) (by decide)).trans_lt ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma bias_two_witness :
    (1 / 5 : ℝ) < relativeBias ⟨2, le_rfl⟩ (1609 / 500) := by
  rw [relativeBias_two, show -(1609 / 500 : ℝ) / 2 = -(1609 / 1000) by norm_num,
    Real.exp_neg, show (1609 / 1000 : ℝ) = (2 : ℝ) * (1609 / 2000) by norm_num,
    show Real.exp ((2 : ℝ) * (1609 / 2000)) = Real.exp (1609 / 2000 : ℝ) ^ (2 : ℕ) from
      Real.exp_nat_mul (1609 / 2000) 2]
  have hpow : Real.exp (1609 / 2000 : ℝ) ^ (2 : ℕ) < (5 : ℝ) := by
    calc
      _ < (559 / 250 : ℝ) ^ (2 : ℕ) :=
        pow_lt_pow_left₀ exp_half_witness_lt (Real.exp_nonneg _) (by decide)
      _ < _ := by norm_num
  rw [← one_div, lt_div_iff₀ (by positivity)]
  nlinarith only [hpow]

noncomputable def targetBias : Ioo (0 : ℝ) 1 :=
  ⟨1 / 5, by norm_num⟩

/-- This lower bound concerns the actual inverse defined by PR #7954. -/
theorem two_concentration_gt :
    (1609 / 500 : ℝ) < concentrationParameter ⟨2, le_rfl⟩ targetBias := by
  apply (strictAnti_relativeBias ⟨2, le_rfl⟩).lt_iff_gt.mp
  rw [relativeBias_concentrationParameter]
  exact bias_two_witness

/-- A closed form for the compact integral with four instruments. -/
theorem relativeBias_four (z : ℝ) (hz : z ≠ 0) :
    relativeBias ⟨4, by decide⟩ (2 * z) = (1 - Real.exp (-z)) / z := by
  have hIntegrand (u : ℝ) :
      Real.exp (-(2 * z) / 2 * biasRate ⟨4, by decide⟩ u) = Real.exp (z * (u - 1)) := by
    congr 1
    have hb : biasRate ⟨4, by decide⟩ u = 1 - u := by
      norm_num [biasRate]
    rw [hb]
    ring
  have hDiff (u : ℝ) :
      HasDerivAt (fun x : ℝ ↦ Real.exp (z * (x - 1)) / z) (Real.exp (z * (u - 1))) u := by
    have hh : HasDerivAt (fun x : ℝ ↦ z * (x - 1)) z u := by
      simpa using ((hasDerivAt_id u).sub_const 1).const_mul z
    have h := ((Real.hasDerivAt_exp _).comp u hh).div_const z
    simpa [Function.comp_def, hz] using h
  have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (z * (u - 1))) volume 0 1 := by
    exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable 0 1
  unfold relativeBias
  simp_rw [hIntegrand]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hDiff u) hint]
  simp [sub_div]

private lemma bias_four_witness :
    (1 / 5 : ℝ) < relativeBias ⟨4, by decide⟩ (99 / 10) := by
  rw [show (99 / 10 : ℝ) = 2 * (99 / 20) by norm_num, relativeBias_four _ (by norm_num)]
  have h : (100 : ℝ) < Real.exp (99 / 20) := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (x := (99 / 20 : ℝ)) (by norm_num) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hneg : Real.exp (-(99 / 20 : ℝ)) < 1 / 100 := by
    rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
    simpa using h
  rw [lt_div_iff₀ (by norm_num)]
  linarith only [hneg]

/-- Lower bound for the exact concentration inverse with four instruments. -/
theorem four_concentration_gt :
    (99 / 10 : ℝ) < concentrationParameter ⟨4, by decide⟩ targetBias := by
  apply (strictAnti_relativeBias ⟨4, by decide⟩).lt_iff_gt.mp
  rw [relativeBias_concentrationParameter]
  exact bias_four_witness

private lemma exp_le_posTaylor {x : ℝ} (hx : 0 ≤ x) {n : ℕ}
    (hsmall : x / (n + 1 : ℝ) ≤ 1 / 2) :
    Real.exp x ≤ (∑ m ∈ Finset.range n, x ^ m / m.factorial) +
      x ^ n / n.factorial * 2 := by
  have hc : ‖(x : ℂ)‖ / (n.succ : ℝ) ≤ 1 / 2 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hx] using hsmall
  have he := Complex.exp_bound' hc
  simp only [← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hx] at he
  linarith only [(abs_le.mp he).2]

private lemma bias_three_witness :
    relativeBias ⟨3, by decide⟩ (784 / 125) < (1 / 5 : ℝ) := by
  let z : ℝ := 392 / 125
  let c (m : ℕ) : ℝ := z ^ m / m.factorial
  let e : ℝ := z ^ (13 : ℕ) / (13 : ℕ).factorial * 2
  let g (u : ℝ) := (∑ m ∈ Finset.range 13, c m * u ^ (2 * m)) + e
  have hr : (784 / 125 : ℝ) = 2 * z := by norm_num [z]
  have hfun (u : ℝ) :
      Real.exp (-(2 * z) / 2 * biasRate ⟨3, by decide⟩ u) =
        Real.exp (-z) * Real.exp (z * u ^ 2) := by
    have hb : biasRate ⟨3, by decide⟩ u = 1 - u ^ (2 : ℕ) := by
      norm_num [biasRate, Real.rpow_natCast]
    rw [hb, ← Real.exp_add]
    congr 1
    ring
  have hg (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : Real.exp (z * u ^ 2) ≤ g u := by
    have hz : 0 ≤ z := by norm_num [z]
    have hzu : 0 ≤ z * u ^ 2 := by positivity
    have hupper : z * u ^ 2 ≤ z :=
      mul_le_of_le_one_right hz (pow_le_one₀ hu.1 hu.2)
    have hsmall : z * u ^ 2 / (13 + 1 : ℝ) ≤ 1 / 2 := by
      dsimp [z] at hupper
      linarith only [hupper]
    have hsum : (∑ m ∈ Finset.range 13, (z * u ^ 2) ^ m / m.factorial) =
        ∑ m ∈ Finset.range 13, c m * u ^ (2 * m) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [mul_pow, pow_mul]
      dsimp [c]
      ring
    have htail : (z * u ^ 2) ^ (13 : ℕ) / (13 : ℕ).factorial * 2 ≤ e := by
      dsimp only [e]
      gcongr
    exact (exp_le_posTaylor hzu hsmall).trans (by rw [hsum]; exact add_le_add_right htail _)
  have hc (m : ℕ) : Continuous (fun u : ℝ ↦ c m * u ^ (2 * m)) := by fun_prop
  have hgc : Continuous (fun u : ℝ ↦ ∑ m ∈ Finset.range 13, c m * u ^ (2 * m)) :=
    continuous_finsetSum _ fun m _ ↦ hc m
  have hExp : Continuous (fun u : ℝ ↦ Real.exp (z * u ^ 2)) := by fun_prop
  have hIntegral : (∫ u : ℝ in (0 : ℝ)..1, Real.exp (z * u ^ 2)) ≤
      (∑ m ∈ Finset.range 13, c m / (2 * m + 1 : ℕ)) + e := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
      (hExp.intervalIntegrable 0 1) ((hgc.add continuous_const).intervalIntegrable 0 1) hg
    refine hmono.trans_eq ?_
    change (∫ u : ℝ in (0 : ℝ)..1, (∑ m ∈ Finset.range 13, c m * u ^ (2 * m)) + e) = _
    rw [intervalIntegral.integral_add (hgc.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1), intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const, sub_zero, one_smul]
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp [div_eq_mul_inv]
    · exact fun m _ ↦ (hc m).intervalIntegrable 0 1
  have hseries : (∑ m ∈ Finset.range 13, c m) ≤ Real.exp z :=
    Real.sum_le_exp_of_nonneg (by norm_num [z]) 13
  have hnumeric : (∑ m ∈ Finset.range 13, c m / (2 * m + 1 : ℕ)) + e <
      (∑ m ∈ Finset.range 13, c m) / 5 := by
    norm_num [Finset.sum_range_succ, Nat.factorial, c, e, z]
  rw [hr, relativeBias]
  simp_rw [hfun]
  rw [intervalIntegral.integral_const_mul, Real.exp_neg]
  have ht := hIntegral.trans_lt (hnumeric.trans_le (div_le_div_of_nonneg_right hseries (by norm_num)))
  exact (mul_lt_mul_of_pos_left ht (inv_pos.mpr (Real.exp_pos _))).trans_eq (by
    field_simp [Real.exp_ne_zero])

/-- Upper bound for the exact concentration inverse with three instruments. -/
theorem three_concentration_lt :
    (concentrationParameter ⟨3, by decide⟩ targetBias : ℝ) < 784 / 125 := by
  apply (strictAnti_relativeBias ⟨3, by decide⟩).lt_iff_gt.mp
  rw [relativeBias_concentrationParameter]
  exact bias_three_witness

/-- If the CDF at the proposed threshold is below the target probability,
then the exact normalized critical value is above the threshold. -/
theorem threshold_lt_critical_of_cdf_lt (k : InstrumentCount) (B p : Ioo (0 : ℝ) 1) (t : ℝ)
    (h : cdf (noncentralChiSquared k.val (concentrationParameter k B)) (k.val * t) < p.1) :
    t < weakInstrumentCriticalValue k B p := by
  by_contra! hcrit
  have hs : (k.val : ℝ) * weakInstrumentCriticalValue k B p ≤ k.val * t :=
    mul_le_mul_of_nonneg_left hcrit (by positivity)
  have hm := monotone_cdf (μ := noncentralChiSquared k.val (concentrationParameter k B)) hs
  rw [cdf_weakInstrumentCriticalValue] at hm
  exact (not_lt_of_ge hm) h

/-- The other direction needed for the strict dip. -/
theorem critical_lt_threshold_of_lt_cdf (k : InstrumentCount) (B p : Ioo (0 : ℝ) 1) (t : ℝ)
    (h : p.1 < cdf (noncentralChiSquared k.val (concentrationParameter k B)) (k.val * t)) :
    weakInstrumentCriticalValue k B p < t := by
  by_contra! hcrit
  have hs : (k.val : ℝ) * t ≤ k.val * weakInstrumentCriticalValue k B p :=
    mul_le_mul_of_nonneg_left hcrit (by positivity)
  have hm := monotone_cdf (μ := noncentralChiSquared k.val (concentrationParameter k B)) hs
  rw [cdf_weakInstrumentCriticalValue] at hm
  exact (not_lt_of_ge hm) h

end InstrumentalVariables.StockYogo7943

#print axioms InstrumentalVariables.StockYogo7943.two_concentration_gt
#print axioms InstrumentalVariables.StockYogo7943.four_concentration_gt
#print axioms InstrumentalVariables.StockYogo7943.three_concentration_lt
#print axioms InstrumentalVariables.StockYogo7943.threshold_lt_critical_of_cdf_lt
#print axioms InstrumentalVariables.StockYogo7943.critical_lt_threshold_of_lt_cdf


/-! The lower-tail CDF of the pinned noncentral chi-squared law
is antitone in its noncentrality. No Poisson mixture is needed here. -/

namespace ProbabilityTheory.StockYogo7943

open MeasureTheory Set
open scoped NNReal

private lemma gaussianMass_eq_shiftedIntegral (m r : ℝ) (hr : 0 ≤ r) :
    gaussianReal m 1 (Icc (-r) r) =
    ENNReal.ofReal (∫ x in (-r - m)..(r - m), gaussianPDFReal 0 1 x) := by
  rw [gaussianReal_apply_eq_integral m one_ne_zero, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  have heq (x : ℝ) : gaussianPDFReal m 1 x = gaussianPDFReal 0 1 (x - m) := by
    simpa using (gaussianPDFReal_sub (μ := 0) (v := 1) x m).symm
  simp_rw [heq]
  rw [intervalIntegral.integral_comp_sub_right]

private lemma gaussianMass_mono (a b r : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hr : 0 ≤ r) :
    gaussianReal b 1 (Icc (-r) r) ≤ gaussianReal a 1 (Icc (-r) r) := by
  rw [gaussianMass_eq_shiftedIntegral b r hr, gaussianMass_eq_shiftedIntegral a r hr]
  apply ENNReal.ofReal_le_ofReal
  let f := gaussianPDFReal 0 1
  let J (l u : ℝ) : ℝ := ∫ x in l..u, f x
  have hf (l u : ℝ) : IntervalIntegrable f volume l u :=
    (integrable_gaussianPDFReal 0 1).intervalIntegrable
  have hadd (x y z : ℝ) : J x y + J y z = J x z :=
    intervalIntegral.integral_add_adjacent_intervals (hf x y) (hf y z)
  have hPoint (x : ℝ) (hx : x ∈ Icc (r - b) (r - a)) : f (x - 2*r) ≤ f x := by
    have hx' : x ≤ r := by linarith [hx.2]
    have hsq : x^2 ≤ (x - 2*r)^2 := by
      nlinarith only [mul_nonneg hr (sub_nonneg.mpr hx')]
    dsimp [f, gaussianPDFReal]
    norm_num only [NNReal.coe_one, mul_one, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by linarith only [hsq])
  have hsh : IntervalIntegrable (fun x ↦ f (x - 2*r)) volume (r - b) (r - a) := by
    apply Continuous.intervalIntegrable
    unfold f gaussianPDFReal
    fun_prop
  have hleft : J (-r - b) (-r - a) ≤ J (r - b) (r - a) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (by linarith : r - b ≤ r - a)
      hsh (hf _ _) hPoint
    rw [intervalIntegral.integral_comp_sub_right] at h
    have h₁ : r - b - 2*r = -r - b := by ring
    have h₂ : r - a - 2*r = -r - a := by ring
    rw [h₁, h₂] at h
    exact h
  change J (-r - b) (r - b) ≤ J (-r - a) (r - a)
  linarith only [hleft, hadd (-r - b) (r - b) (r - a), hadd (-r - b) (-r - a) (r - a)]

private lemma gaussianSquare_threshold_mono (a b t : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    gaussianReal b 1 ((fun x : ℝ ↦ x ^ 2) ⁻¹' Iic t) ≤
    gaussianReal a 1 ((fun x : ℝ ↦ x ^ 2) ⁻¹' Iic t) := by
  by_cases ht : 0 ≤ t
  · have hset : (fun x : ℝ ↦ x ^ 2) ⁻¹' Iic t =
        Icc (-Real.sqrt t) (Real.sqrt t) := by
      ext x
      change x ^ (2 : ℕ) ≤ t ↔ -Real.sqrt t ≤ x ∧ x ≤ Real.sqrt t
      rw [← abs_le, ← abs_of_nonneg (Real.sqrt_nonneg t), ← sq_le_sq, Real.sq_sqrt ht]
    rw [hset]
    exact gaussianMass_mono a b (Real.sqrt t) ha hab (Real.sqrt_nonneg _)
  · have hset : (fun x : ℝ ↦ x ^ 2) ⁻¹' Iic t = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      linarith [sq_nonneg x]
    simp [hset]

/-- Greater noncentrality cannot increase the lower-tail probability. -/
theorem noncentralChiSquared_Iic_antitone (n : ℕ) (t : ℝ) :
    Antitone (fun δ : ℝ≥0 ↦ noncentralChiSquared n δ (Iic t)) := by
  intro d₁ d₂ hd
  cases n with
  | zero => simp
  | succ n =>
    have hs (d : ℝ≥0) :
        noncentralChiSquared (n + 1) d (Iic t) =
          ∫⁻ z : Fin n → ℝ,
            gaussianReal (Real.sqrt d) 1
              ((fun x : ℝ ↦ x ^ 2) ⁻¹' Iic (t - noncentralChiSquaredStatistic n z))
            ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
      let f (z : ℝ × (Fin n → ℝ)) := z.1 ^ 2 + noncentralChiSquaredStatistic n z.2
      have hm : Measurable f := by fun_prop
      rw [noncentralChiSquared_succ, Measure.map_apply hm measurableSet_Iic,
        Measure.prod_apply_symm (measurableSet_Iic.preimage hm)]
      apply lintegral_congr
      intro z
      apply congrArg (gaussianReal (Real.sqrt d) 1)
      ext x
      change x ^ (2 : ℕ) + noncentralChiSquaredStatistic n z ≤ t ↔
        x ^ (2 : ℕ) ≤ t - noncentralChiSquaredStatistic n z
      exact le_sub_iff_add_le.symm
    change noncentralChiSquared (n + 1) d₂ (Iic t) ≤ noncentralChiSquared (n + 1) d₁ (Iic t)
    rw [hs, hs]
    exact lintegral_mono (fun z ↦ gaussianSquare_threshold_mono _ _ _
      (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by exact_mod_cast hd)))

/-- The equivalent result for the real-valued CDF API. -/
theorem noncentralChiSquared_cdf_antitone (n : ℕ) (t : ℝ) :
    Antitone (fun δ : ℝ≥0 ↦ cdf (noncentralChiSquared n δ) t) := by
  intro a b hab
  simp only [cdf_eq_real, Measure.real]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (noncentralChiSquared_Iic_antitone n t hab)

end ProbabilityTheory.StockYogo7943

#print axioms ProbabilityTheory.StockYogo7943.noncentralChiSquared_Iic_antitone
#print axioms ProbabilityTheory.StockYogo7943.noncentralChiSquared_cdf_antitone

namespace InstrumentalVariables.StockYogo7943

open ProbabilityTheory Set
open scoped NNReal

/-- Once the tested fixed-noncentrality lower tail exceeds 95%, its
strict inequality transfers to the exact concentration inverse. -/
theorem k3_critical_lt_threshold_of_fixed_cdf
    (h : (19 / 20 : ℝ) < cdf (noncentralChiSquared 3 (784 / 125)) (4953 / 250)) :
    weakInstrumentCriticalValue ⟨3, by decide⟩ targetBias
      ⟨19 / 20, by norm_num⟩ < (1651 / 250 : ℝ) := by
  apply critical_lt_threshold_of_lt_cdf
  change (19 / 20 : ℝ) < cdf (noncentralChiSquared 3 (concentrationParameter ⟨3, by decide⟩
    targetBias)) (3 * (1651 / 250))
  rw [show (3 : ℝ) * (1651 / 250) = 4953 / 250 by norm_num]
  have hc : concentrationParameter ⟨3, by decide⟩ targetBias ≤ (784 / 125 : ℝ≥0) := by
    exact_mod_cast three_concentration_lt.le
  exact h.trans_le (ProbabilityTheory.StockYogo7943.noncentralChiSquared_cdf_antitone 3
    (4953 / 250) hc)

end InstrumentalVariables.StockYogo7943

#print axioms InstrumentalVariables.StockYogo7943.k3_critical_lt_threshold_of_fixed_cdf


/-!
A direct rational estimate for the short standard Gaussian interval in #7943.
Uses a uniform remainder on the degree-eleven exponential Taylor polynomial.
-/
namespace ProbabilityTheory.StockYogo7943

open MeasureTheory Set Finset
open scoped NNReal

private theorem local_exp_error {y : ℝ} (hy : |y| ≤ 2) :
    |Real.exp y - ∑ j ∈ range 12, y ^ j / j.factorial| ≤
      (2 : ℝ) ^ (12 : ℕ) / (12 : ℕ).factorial * 2 := by
  have hx : ‖(y : ℂ)‖ / (12 : ℕ).succ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
    linarith
  have h : |Real.exp y - ∑ j ∈ range 12, y ^ j / j.factorial| ≤
      |y| ^ (12 : ℕ) / (12 : ℕ).factorial * 2 := by
    convert Complex.exp_bound' hx <;> norm_cast
  apply h.trans
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy _) (by positivity))
    (by norm_num)

private noncomputable def seriesTerm (j : ℕ) (x : ℝ) : ℝ :=
  (-(x ^ 2) / 2) ^ j / j.factorial

private theorem integral_seriesTerm (j : ℕ) (a : ℝ) :
    (∫ x in (0 : ℝ)..a, seriesTerm j x) =
      ((-1 / 2 : ℝ) ^ j / j.factorial) * (a ^ (2*j+1) / (↑(2*j) + 1 : ℝ)) := by
  have e : seriesTerm j = fun x : ℝ ↦
      ((-1 / 2 : ℝ) ^ j / j.factorial) * x ^ (2 * j) := by
    funext x
    unfold seriesTerm
    rw [show -(x^2) / 2 = (-1/2 : ℝ) * (x^2) by ring, mul_pow, pow_mul]
    ring
  rw [e, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]

private noncomputable def expErr : ℝ :=
  (2 : ℝ) ^ (12 : ℕ) / (12 : ℕ).factorial * 2

private theorem local_polynomial_lower_bound :
    (474099 / 1000000 : ℝ) * (25067 / 10000) <
      ∫ x in (0 : ℝ)..(9733 / 5000), Real.exp (-(x^2)/2) := by
  let a : ℝ := 9733 / 5000
  let P (x : ℝ) := ∑ j ∈ range 12, seriesTerm j x
  have hp : Continuous P := by unfold P seriesTerm; fun_prop
  have hc : Continuous (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2)) := by fun_prop
  have hmon : (∫ x in (0 : ℝ)..a, P x - expErr) ≤
        ∫ x in (0 : ℝ)..a, Real.exp (-(x ^ 2) / 2) := by
    apply intervalIntegral.integral_mono_on (by unfold a; norm_num)
      ((hp.sub continuous_const).intervalIntegrable ..) (hc.intervalIntegrable ..)
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx2 : x ≤ 2 := hx.2.trans (by unfold a; norm_num)
    have hy : |-(x^2)/2| ≤ 2 := by
      rw [abs_of_nonpos (by exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))]
      nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx2)]
    have e : -expErr ≤ Real.exp (-(x ^ 2) / 2) - P x :=
      (abs_le.mp (local_exp_error hy)).1
    exact sub_le_comm.mp (by linarith only [e])
  refine lt_of_lt_of_le ?_ hmon
  rw [intervalIntegral.integral_sub (hp.intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..), intervalIntegral.integral_const, smul_eq_mul]
  unfold P
  rw [intervalIntegral.integral_finsetSum (f := seriesTerm) (by
    intro j _
    exact (show Continuous (seriesTerm j) by unfold seriesTerm; fun_prop).intervalIntegrable ..)]
  simp_rw [integral_seriesTerm]
  norm_num [a, expErr, Finset.sum_range_succ, Nat.factorial]

/-- Verified one-sided lower bound used by the k=3 fixed-parameter certificate. -/
theorem k3_local_normal_mass :
    (474099 / 1000000 : ℝ) <
      ∫ x in (0 : ℝ)..(9733 / 5000), gaussianPDFReal 0 1 x := by
  have hS : Real.sqrt (2 * Real.pi) < (25067 / 10000 : ℝ) :=
    (Real.sqrt_lt (by positivity) (by norm_num)).2 (by linarith only [Real.pi_lt_d4])
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [intervalIntegral.integral_const_mul, inv_mul_eq_div,
    lt_div_iff₀ (by positivity : 0 < Real.sqrt (2 * Real.pi))]
  exact lt_trans (mul_lt_mul_of_pos_left hS (by norm_num)) local_polynomial_lower_bound

end ProbabilityTheory.StockYogo7943

#print axioms ProbabilityTheory.StockYogo7943.k3_local_normal_mass


/-!
The verified normal short integral discharges the last k=3 premise.
The two even-dimensional CDF inequalities are outside the scope of this file.
-/

namespace ProbabilityTheory.StockYogo7943

theorem k3_fixed_cdf_gt :
    (19 / 20 : ℝ) < cdf (noncentralChiSquared 3 (784 / 125)) (4953 / 250) :=
  k3_fixed_cdf_gt_of_short_normal_integral k3_local_normal_mass

end ProbabilityTheory.StockYogo7943

namespace InstrumentalVariables.StockYogo7943

open ProbabilityTheory Set

/-- The exact three-instrument Stock–Yogo analytic critical value lies strictly
below the separator at tolerated bias 1/5 and quantile level 19/20. -/
theorem k3_critical_lt_threshold :
    weakInstrumentCriticalValue ⟨3, by decide⟩ targetBias
      ⟨19 / 20, by norm_num⟩ < (1651 / 250 : ℝ) :=
  k3_critical_lt_threshold_of_fixed_cdf ProbabilityTheory.StockYogo7943.k3_fixed_cdf_gt

end InstrumentalVariables.StockYogo7943

#print axioms ProbabilityTheory.StockYogo7943.k3_fixed_cdf_gt
#print axioms InstrumentalVariables.StockYogo7943.k3_critical_lt_threshold
