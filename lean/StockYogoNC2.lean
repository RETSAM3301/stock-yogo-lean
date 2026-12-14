import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import FormalConjecturesForMathlib.Probability.Distributions.NoncentralChiSquared
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ProbabilityTheory.StockYogo7943.NC2
open MeasureTheory Set
open scoped NNReal
noncomputable section

/-- Finite product underlying the normalized even sine moments. -/
theorem betaFactor (n : ℕ) :
    (∏ i ∈ Finset.range n, (2 * (i : ℝ) + 1) / (2 * i + 2)) =
      ((2*n).factorial : ℝ) / (4^n * (n.factorial : ℝ)^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, show 2*(n+1) = 2*n+1+1 by omega,
      Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n), Nat.factorial_succ n, pow_succ]
    push_cast
    have hA : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
    have hB : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    field_simp
    ring

theorem sinMoment (v : ℝ) (j : ℕ) :
    (∫ θ in (0:ℝ)..Real.pi,
      (v * Real.sin θ) ^ (2*j) / ((2*j).factorial : ℝ)) =
      Real.pi * ((v^2 / 4)^j / (j.factorial : ℝ)^2) := by
  simp_rw [mul_pow v (Real.sin _)]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_sin_pow_even,
    betaFactor, pow_mul, div_pow]
  have h : (0 : ℝ) < ((2*j).factorial : ℝ) := by positivity
  field_simp

/-- Angular averaging gives a finite lower bound without a Poisson-mixture identity. -/
theorem angular_lower (v : ℝ) (N : ℕ) :
    2 * Real.pi * (∑ j ∈ Finset.range N, ((v^2 / 4)^j / (j.factorial : ℝ)^2)) ≤
      ∫ θ in -Real.pi..Real.pi, Real.exp (v * Real.sin θ) := by
  let f := fun θ : ℝ => Real.exp (v * Real.sin θ)
  have hf : Continuous f := by unfold f; fun_prop
  have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) f
  rw [neg_zero] at hneg
  have hang :
      (∫ θ in -Real.pi..Real.pi, f θ) =
      2 * ∫ θ in (0:ℝ)..Real.pi, Real.cosh (v * Real.sin θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-Real.pi) 0)
         (hf.intervalIntegrable 0 Real.pi), ← hneg, add_comm,
        ← intervalIntegral.integral_add (hf.intervalIntegrable _ _)
          ((show Continuous (fun x => f (-x)) from hf.comp continuous_neg).intervalIntegrable _ _),
        ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [f, Real.sin_neg, mul_neg, Real.cosh_eq]
    ring
  change _ ≤ ∫ θ in -Real.pi..Real.pi, f θ
  rw [hang, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let g := fun (j : ℕ) (θ : ℝ) =>
    (v * Real.sin θ)^(2*j) / ((2*j).factorial : ℝ)
  have hc (j : ℕ) : Continuous (g j) := by unfold g; fun_prop
  have hpoly :
      (∫ θ in (0 : ℝ)..Real.pi, ∑ j ∈ Finset.range N, g j θ) =
        Real.pi * ∑ j ∈ Finset.range N, (v^2 / 4)^j / (j.factorial : ℝ)^2 := by
    rw [intervalIntegral.integral_finsetSum
      (f := g) (fun j _ => (hc j).intervalIntegrable _ _), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => sinMoment v j)
  rw [← hpoly]
  apply intervalIntegral.integral_mono_on Real.pi_pos.le
    ((continuous_finsetSum _ fun j _ => hc j).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro θ _
  rw [Real.cosh_eq_tsum]
  exact (Real.hasSum_cosh _).summable.sum_le_tsum _ (by
    intro i _
    unfold g
    rw [pow_mul]
    positivity)

theorem shiftedPair (δ : ℝ≥0) :
    noncentralChiSquared 2 δ =
      ((gaussianReal 0 1).prod (gaussianReal (Real.sqrt δ) 1)).map
        (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2) := by
  have hv : noncentralChiSquaredGaussian 2 δ =
      Measure.pi ![gaussianReal (Real.sqrt δ) 1, gaussianReal 0 1] := by
    unfold noncentralChiSquaredGaussian
    congr 1
    funext i
    revert i
    refine Fin.forall_fin_two.mpr ?_
    constructor <;> simp [noncentralChiSquaredMean]
  rw [noncentralChiSquared, hv, ← Measure.prod_swap,
    Measure.map_map (by fun_prop) measurable_swap,
    ← (measurePreserving_finTwoArrow_vec (gaussianReal (Real.sqrt δ) 1)
          (gaussianReal 0 1)).map_eq,
    Measure.map_map (by fun_prop) MeasurableEquiv.finTwoArrow.measurable]
  congr 1
  funext z
  rw [noncentralChiSquaredStatistic, Fin.sum_univ_two]
  exact add_comm _ _

theorem pair_density (δ : ℝ≥0) (p : ℝ × ℝ) :
    gaussianPDFReal 0 1 (polarCoord.symm p).1 *
       gaussianPDFReal (Real.sqrt δ) 1 (polarCoord.symm p).2 =
    Real.exp (-(p.1 ^ 2 / 2 + (δ:ℝ) / 2)) / (2 * Real.pi) *
      Real.exp (Real.sqrt δ * p.1 * Real.sin p.2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have hp : 0 ≤ (2 * Real.pi) := by positivity
  let z := polarCoord.symm p
  calc
    _ = ((Real.sqrt (2 * Real.pi)) ^ (2 : ℕ))⁻¹ *
        (Real.exp (-(z.1 ^ 2) / 2) * Real.exp (-((z.2 - Real.sqrt δ)^2) / 2)) := by
      rw [← inv_pow]
      unfold z
      ring
    _ = _ := by
      have he : -(z.1 ^ 2) / 2 + -((z.2 - Real.sqrt δ)^2) / 2 =
          -(p.1 ^ 2 / 2 + (δ:ℝ) / 2) + Real.sqrt δ * p.1 * Real.sin p.2 := by
        change -((p.1 * Real.cos p.2)^2) / 2 + -((p.1 * Real.sin p.2 - Real.sqrt δ)^2) / 2 = _
        nlinarith only [congrArg (fun (x : ℝ) => p.1^2 * x) (Real.cos_sq_add_sin_sq p.2),
          Real.sq_sqrt δ.coe_nonneg]
      rw [Real.sq_sqrt hp, ← Real.exp_add, he, Real.exp_add]
      ring

theorem radial_subst (G : ℝ → ENNReal) :
    (∫⁻ u in Ioi (0:ℝ), G u) =
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * G (r^2/2) := by
  let F : ℝ → ℝ := fun r => r^2 / 2
  have hi : F '' Ioi (0:ℝ) = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact div_pos (pow_pos (mem_Ioi.mp hr) _) (by norm_num)
    · intro hu
      have hp : 0 < 2*u := mul_pos (by norm_num) (mem_Ioi.mp hu)
      refine ⟨Real.sqrt (2*u), Real.sqrt_pos.mpr hp, ?_⟩
      unfold F
      rw [Real.sq_sqrt hp.le]
      ring
  have hinj : InjOn F (Ioi 0) := by
    intro r hr s hs he
    apply (sq_eq_sq₀ (mem_Ioi.mp hr).le (mem_Ioi.mp hs).le).mp
    unfold F at he
    linarith
  have hd : ∀ r ∈ Ioi (0:ℝ), HasDerivWithinAt F r (Ioi (0:ℝ)) r := by
    intro r _
    have hh := ((hasDerivAt_id' r).pow 2).div_const (2:ℝ)
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at hh
    show HasDerivWithinAt (fun x : ℝ => x ^ 2 / 2) r (Ioi 0) r
    rw [show HasDerivWithinAt (fun x : ℝ => x ^ 2 / 2) r (Ioi 0) r ↔ HasDerivWithinAt (fun x : ℝ => x ^ 2 / 2) (2*r/2) (Ioi 0) r by rw [show 2*r/2 = r by ring]]
    exact hh.hasDerivWithinAt
  calc
    _ = ∫⁻ u in F '' Ioi 0, G u := by rw [hi]
    _ = _ := by
      rw [lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun r => r)
        measurableSet_Ioi hd hinj]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      simp only [F, abs_of_pos (mem_Ioi.mp hr)]

/-- Integrating a nonnegative test function against the shifted radial law. -/
theorem polar_lintegral (δ : ℝ≥0) (G : ℝ → ENNReal) (hG : Measurable G) :
    (∫⁻ x, G (x/2) ∂noncentralChiSquared 2 δ) =
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r *
         (G (r^2 / 2) * ENNReal.ofReal
           (Real.exp (-(r^2 / 2 + (δ:ℝ)/2))/(2*Real.pi))) *
         ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal
           (Real.exp (Real.sqrt δ * r * Real.sin θ)) := by
  let f : ℝ × ℝ → ℝ := fun z => z.1^2 + z.2^2
  have hm : Measurable f := by unfold f; fun_prop
  rw [shiftedPair, lintegral_map (by fun_prop) hm,
    gaussianReal_of_var_ne_zero _ one_ne_zero,
    gaussianReal_of_var_ne_zero _ one_ne_zero,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ← Measure.volume_eq_prod, ← lintegral_comp_polarCoord_symm]
  let h : ℝ × ℝ → ENNReal := fun p =>
    ENNReal.ofReal p.1 *
      (G (p.1^2 / 2) * ENNReal.ofReal
        (Real.exp (-(p.1^2/2 + (δ:ℝ)/2))/(2*Real.pi))) *
        ENNReal.ofReal (Real.exp (Real.sqrt δ * p.1 * Real.sin p.2))
  trans ∫⁻ p in polarCoord.target, h p
  · apply lintegral_congr
    intro p
    have hnorm : f (polarCoord.symm p) = p.1 ^ 2 := by
      change (p.1 * Real.cos p.2)^2 + (p.1 * Real.sin p.2)^2 = p.1 ^ 2
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    simp only [Pi.mul_apply, smul_eq_mul, hnorm, gaussianPDF, h]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      pair_density, ENNReal.ofReal_mul (by positivity)]
    ac_rfl
  · change (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, h p) = _
    have hm' : Measurable h := by unfold h; fun_prop
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod h hm'.aemeasurable]
    apply lintegral_congr
    intro r
    unfold h
    exact lintegral_const_mul (μ := volume.restrict (Ioo (-Real.pi) Real.pi)) (ENNReal.ofReal r *
      (G (r^2 / 2) * ENNReal.ofReal (Real.exp (-(r^2/2 + (δ:ℝ)/2))/(2*Real.pi)))) (show Measurable
      (fun θ => ENNReal.ofReal (Real.exp (Real.sqrt δ * r * Real.sin θ))) by fun_prop)

/-- The pinned two-dimensional law dominates a finite nonnegative polynomial
times the central radial density, tested against any measurable nonnegative
weight. No global convergence of an angular series is needed. -/
theorem lower_lintegral (δ : ℝ≥0) (N : ℕ) (g : ℝ → ℝ) (hg : Measurable g)
    (h0 : ∀ x, 0 ≤ g x) :
    (∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (g u * Real.exp (-(u + (δ:ℝ)/2)) *
       ∑ j ∈ Finset.range N, ((δ:ℝ)/2 * u)^j / (j.factorial : ℝ)^2)) ≤
      ∫⁻ x, ENNReal.ofReal (g (x/2)) ∂noncentralChiSquared 2 δ := by
  rw [radial_subst, polar_lintegral δ _ hg.ennreal_ofReal]
  apply setLIntegral_mono' measurableSet_Ioi
  intro r hr
  let v := Real.sqrt δ * r
  let A : ℝ → ℝ := fun θ => Real.exp (v * Real.sin θ)
  have ha : Continuous A := by unfold A; fun_prop
  have hA : IntegrableOn A (Ioo (-Real.pi) Real.pi) :=
    (ha.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hA₀ : ∀ θ, 0 ≤ A θ := fun θ => (Real.exp_pos _).le
  have hp : (0:ℝ) < 2 * Real.pi := by positivity
  have hc : v^2 / 4 = (δ:ℝ)/2 * (r^2/2) := by
    unfold v
    rw [mul_pow, Real.sq_sqrt δ.coe_nonneg]
    ring
  have hθ :
      2 * Real.pi * (∑ j ∈ Finset.range N,
        ((δ:ℝ)/2 * (r^2/2))^j / (j.factorial : ℝ)^2) ≤
        ∫ θ in Ioo (-Real.pi) Real.pi, A θ := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      ← hc]
    exact angular_lower v N
  rw [← ofReal_integral_eq_lintegral_ofReal hA (ae_of_all _ hA₀)]
  rw [mul_assoc (ENNReal.ofReal r)]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [← ENNReal.ofReal_mul (h0 _), ← ENNReal.ofReal_mul (mul_nonneg (h0 _) (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc (g (r^2/2)) _ (2 * Real.pi), div_mul_eq_mul_div _ (2 * Real.pi),
    le_div_iff₀ hp, mul_assoc (g _ * Real.exp _), mul_comm _ (2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left hθ (mul_nonneg (h0 _) (Real.exp_pos _).le)

/-- Public real-valued interface. In particular g can be a threshold
indicator (two degrees of freedom) or the survival kernel of an independent
central pair (four degrees of freedom). -/
theorem lower_integral (δ : ℝ≥0) (N : ℕ) (g : ℝ → ℝ) (hg : Measurable g)
    (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1) :
    (∫ u in Ioi (0:ℝ), g u * Real.exp (-(u + (δ:ℝ)/2)) *
       ∑ j ∈ Finset.range N, ((δ:ℝ)/2 * u)^j / (j.factorial : ℝ)^2) ≤
      ∫ x, g (x/2) ∂noncentralChiSquared 2 δ := by
  let w : ℝ → ℝ := fun u => g u * Real.exp (-(u + (δ:ℝ)/2)) *
       ∑ j ∈ Finset.range N, ((δ:ℝ)/2 * u)^j / (j.factorial : ℝ)^2
  have hm : Measurable w := by unfold w; fun_prop
  have hv : Measurable (fun x : ℝ => g (x/2)) := by fun_prop
  have hw : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] w := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ ?_)
    intro u hu
    have hu' : 0 < u := hu
    exact mul_nonneg (mul_nonneg (h0 _) (Real.exp_pos _).le)
      (Finset.sum_nonneg fun j _ => by positivity)
  have htop : (∫⁻ x, ENNReal.ofReal (g (x/2)) ∂noncentralChiSquared 2 δ) < ⊤ := by
    calc
      _ ≤ ∫⁻ _x, (1:ENNReal) ∂noncentralChiSquared 2 δ := by
        apply lintegral_mono
        intro x
        exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (h1 (x/2))
      _ < ⊤ := by simp
  rw [integral_eq_lintegral_of_nonneg_ae hw hm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => h0 (x/2)) hv.aestronglyMeasurable]
  exact ENNReal.toReal_mono htop.ne (lower_lintegral δ N g hg h0)

end
end ProbabilityTheory.StockYogo7943.NC2
#print axioms ProbabilityTheory.StockYogo7943.NC2.lower_integral

