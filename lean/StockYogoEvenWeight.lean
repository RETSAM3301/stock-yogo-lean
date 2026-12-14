import StockYogoEven
import StockYogoK3Verified
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp

namespace ProbabilityTheory.StockYogo7943EvenWeight

open MeasureTheory Set
open scoped NNReal ENNReal

/-- Survival probability of the central-two addend, conditional on the
realized raw (not divided by two) value of the shifted-two statistic. -/
noncomputable def survivalWeight (t y : ℝ) : ℝ :=
  Real.exp (-(max (t - y) 0 / 2))

theorem measurable_survivalWeight (t : ℝ) : Measurable (survivalWeight t) := by
  unfold survivalWeight
  fun_prop

/-- Exact central-two survival for every real cutoff, including s < 0. -/
theorem centralTwo_Ioi (s : ℝ) :
    noncentralChiSquared 2 0 (Ioi s) = ENNReal.ofReal (Real.exp (-(max s 0 / 2))) := by
  have h := prob_compl_eq_one_sub (μ := noncentralChiSquared 2 0)
    (measurableSet_Iic (a := s))
  rw [compl_Iic] at h
  rw [h, StockYogo7943.centralTwoTailFormula_holds s]
  by_cases hs : 0 ≤ s
  · have hpos : 0 ≤ 1 - Real.exp (-(s / 2)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    rw [max_eq_left hs, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hpos]
    congr 1
    ring
  · have hn : 1 - Real.exp (-(s / 2)) ≤ 0 :=
      sub_nonpos.mpr (Real.one_le_exp_iff.mpr (by linarith))
    rw [max_eq_right (le_of_not_ge hs), ENNReal.ofReal_eq_zero.mpr hn,
      tsub_zero, zero_div, neg_zero, Real.exp_zero, ENNReal.ofReal_one]

/-- Exact positive upper-tail integral. The weight is one beyond t and is
`exp (-(t-y)/2)` on y ≤ t. -/
theorem noncentralChiSquared_four_Ioi_lintegral (δ : ℝ≥0) (t : ℝ) :
    noncentralChiSquared 4 δ (Ioi t) =
      ∫⁻ y, ENNReal.ofReal (survivalWeight t y) ∂(noncentralChiSquared 2 δ) := by
  let f (z : ℝ × ℝ) := z.1 + z.2
  have hf : Measurable f := by unfold f; fun_prop
  rw [StockYogo7943Even.noncentralChiSquared_four_eq_pair_sum,
    Measure.map_apply hf measurableSet_Ioi, Measure.prod_apply (hf measurableSet_Ioi)]
  apply lintegral_congr
  intro x
  rw [survivalWeight, ← centralTwo_Ioi (t - x)]
  congr 1
  ext y
  change t < x + y ↔ t - x < y
  constructor <;> intro h <;> linarith


/-- On the half scale u=y/2, the central addend has exponential rate one. -/
noncomputable def halfWeight (x u : ℝ) : ℝ := Real.exp (-(max (x - u) 0))

theorem halfWeight_eq_raw (x y : ℝ) :
    halfWeight x (y / 2) = survivalWeight (2 * x) y := by
  unfold halfWeight survivalWeight
  by_cases h : 0 ≤ x - y / 2
  · rw [max_eq_left h, max_eq_left (show 0 ≤ 2*x-y by linarith)]
    congr 1
    ring
  · rw [max_eq_right (le_of_not_ge h), max_eq_right (show 2*x-y ≤ 0 by linarith), zero_div]

/-- A single truncated polar-density summand on the half scale u=y/2. -/
noncomputable def halfDensityTerm (q : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-(u + q)) * (q * u) ^ j / (j.factorial : ℝ)^2

/-- The contribution below the cutoff of one finite density summand.
It adds the (j+1)-st term to the central survival polynomial. -/
theorem integral_halfWeight_mul_halfDensityTerm (q x : ℝ) (hx : 0 ≤ x) (j : ℕ) :
    (∫ u in (0 : ℝ)..x, halfWeight x u * halfDensityTerm q j u) =
      Real.exp (-(x + q)) *
        ((q ^ j / (j.factorial : ℝ)) * x ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
  let C : ℝ := Real.exp (-(x + q)) * q ^ j / (j.factorial : ℝ)^2
  have hpoint (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) x) :
      halfWeight x u * halfDensityTerm q j u = C * u ^ j := by
    rw [uIcc_of_le hx] at hu
    have hu' : 0 ≤ x - u := sub_nonneg.mpr hu.2
    have hExp : Real.exp (-(x - u)) * Real.exp (-(u + q)) =
        Real.exp (-(x + q)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold halfWeight halfDensityTerm C
    rw [max_eq_left hu', mul_pow, ← hExp]
    ring
  rw [intervalIntegral.integral_congr hpoint, intervalIntegral.integral_const_mul, integral_pow]
  dsimp only [C]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Stable interface for any finite polar-density lower bound stated against
all measurable tests g in [0,1] on the half scale. -/
def HalfRadialComparison (δ : ℝ≥0) (N : ℕ) : Prop :=
  ∀ g : ℝ → ℝ, Measurable g → (∀ u, 0 ≤ g u) → (∀ u, g u ≤ 1) →
    (∫ u in Ioi (0 : ℝ), g u * Real.exp (-(u + (δ : ℝ) / 2)) *
      (∑ j ∈ Finset.range N, ((δ : ℝ) / 2 * u) ^ j / (j.factorial : ℝ)^2)) ≤
    ∫ y : ℝ, g (y / 2) ∂(noncentralChiSquared 2 δ)

/-- The abstract half-scale radial comparison applies to the exact pinned
four-dimensional upper tail, conditional on the stated radial lower bound. -/
theorem four_Ioi_lower_of_halfRadialComparison {δ : ℝ≥0} {N : ℕ}
    (h : HalfRadialComparison δ N) (x : ℝ) :
    (∫ u in Ioi (0 : ℝ), halfWeight x u * Real.exp (-(u + (δ : ℝ) / 2)) *
      (∑ j ∈ Finset.range N, ((δ : ℝ) / 2 * u) ^ j / (j.factorial : ℝ)^2)) ≤
      (noncentralChiSquared 4 δ (Ioi (2 * x))).toReal := by
  have hm : Measurable (halfWeight x) := by unfold halfWeight; fun_prop
  have hp (u : ℝ) : 0 ≤ halfWeight x u := by unfold halfWeight; positivity
  have hu (u : ℝ) : halfWeight x u ≤ 1 := by
    unfold halfWeight
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))
  have h₀ := h (halfWeight x) hm hp hu
  simp_rw [halfWeight_eq_raw] at h₀
  rw [noncentralChiSquared_four_Ioi_lintegral,
    ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y ↦ show 0 ≤ survivalWeight (2 * x) y from Real.exp_nonneg _)
      (measurable_survivalWeight _).aestronglyMeasurable]
  exact h₀


/-- The first n terms of the exponential series. -/
noncomputable def expPartial (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, x ^ j / (j.factorial : ℝ)

theorem expPartial_succ (n : ℕ) (x : ℝ) :
    expPartial (n + 1) x = expPartial n x + x ^ n / (n.factorial : ℝ) := by
  exact Finset.sum_range_succ _ _

/-- Required input shared with k=2: the unweighted improper monomial
integral, with integrability on the same tail. -/
def BareExteriorMoment (x : ℝ) (j : ℕ) : Prop :=
  IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ j) (Ioi x) ∧
    (∫ u in Ioi x, Real.exp (-u) * u ^ j) =
      Real.exp (-x) * (j.factorial : ℝ) * expPartial (j + 1) x

/-- Split the weighted term at x. The exterior part is precisely the
ordinary k=2 term E_j(x); the interior adds the next monomial. -/
theorem integral_weighted_term (q x : ℝ) (hx : 0 ≤ x) (j : ℕ)
    (hj : BareExteriorMoment x j) :
    IntegrableOn (fun u ↦ halfWeight x u * halfDensityTerm q j u) (Ioi 0) ∧
    (∫ u in Ioi (0 : ℝ), halfWeight x u * halfDensityTerm q j u) =
      Real.exp (-(x + q)) * (q ^ j / (j.factorial : ℝ) * expPartial (j + 2) x) := by
  let C : ℝ := Real.exp (-q) * q ^ j / (j.factorial : ℝ)^2
  have hEq : EqOn (fun u : ℝ ↦ halfWeight x u * halfDensityTerm q j u)
      (fun u : ℝ ↦ C * (Real.exp (-u) * u ^ j)) (Ioi x) := by
    intro u hu
    change x < u at hu
    simp only [halfWeight, halfDensityTerm, C]
    rw [max_eq_right (by linarith : x - u ≤ 0), neg_zero, Real.exp_zero, one_mul,
      show -(u + q) = -q + -u by ring, Real.exp_add, mul_pow]
    ring
  have hTail : IntegrableOn (fun u ↦ halfWeight x u * halfDensityTerm q j u) (Ioi x) :=
    IntegrableOn.congr_fun (hj.1.const_mul C) hEq.symm measurableSet_Ioi
  have hCont : Continuous (fun u ↦ halfWeight x u * halfDensityTerm q j u) := by
    unfold halfWeight halfDensityTerm
    fun_prop
  have hInt : IntervalIntegrable (fun u ↦ halfWeight x u * halfDensityTerm q j u)
      volume 0 x := hCont.intervalIntegrable 0 x
  refine ⟨(Ioc_union_Ioi_eq_Ioi hx) ▸
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hInt).union hTail, ?_⟩
  rw [← intervalIntegral.integral_interval_add_Ioi' hInt hTail,
    integral_halfWeight_mul_halfDensityTerm q x hx j,
    setIntegral_congr_fun measurableSet_Ioi hEq, MeasureTheory.integral_const_mul, hj.2,
    expPartial_succ (j + 1)]
  dsimp only [C]
  rw [show -(x + q) = -q + -x by ring, Real.exp_add,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  have hj' : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The weighted finite integral equals the original rational polynomial
times the exponential factor, conditional only on the bare exterior moments. -/
theorem integral_weighted_finite_sum (q x : ℝ) (hx : 0 ≤ x) (N : ℕ)
    (hExt : ∀ j ∈ Finset.range N, BareExteriorMoment x j) :
    (∫ u in Ioi (0 : ℝ), halfWeight x u * Real.exp (-(u + q)) *
      (∑ j ∈ Finset.range N, (q * u) ^ j / (j.factorial : ℝ)^2)) =
    Real.exp (-(x + q)) *
      ∑ j ∈ Finset.range N, q ^ j / (j.factorial : ℝ) * expPartial (j + 2) x := by
  have hsum :
      (fun u : ℝ ↦ halfWeight x u * Real.exp (-(u + q)) *
        (∑ j ∈ Finset.range N, (q * u) ^ j / (j.factorial : ℝ)^2)) =
      fun u : ℝ ↦ ∑ j ∈ Finset.range N, halfWeight x u * halfDensityTerm q j u := by
    funext u
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold halfDensityTerm
    ring
  rw [hsum, MeasureTheory.integral_finsetSum (Finset.range N)
    (fun j hj ↦ (integral_weighted_term q x hx j (hExt j hj)).1),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ (integral_weighted_term q x hx j (hExt j hj)).2

/-- The independent radial, exterior-integral and strict arithmetic inputs
suffice for the k=4 witness. No assumption is made about those other proofs. -/
theorem four_witness_of_radial_exterior_arithmetic {δ : ℝ≥0} {N : ℕ}
    (hRadial : HalfRadialComparison δ N) {x p : ℝ} (hx : 0 ≤ x)
    (hExt : ∀ j ∈ Finset.range N, BareExteriorMoment x j)
    (hArith : p < Real.exp (-(x + (δ : ℝ) / 2)) *
      ∑ j ∈ Finset.range N, ((δ : ℝ) / 2) ^ j / (j.factorial : ℝ) * expPartial (j + 2) x) :
    p < (noncentralChiSquared 4 δ (Ioi (2 * x))).toReal := by
  apply hArith.trans_le
  rw [← integral_weighted_finite_sum ((δ : ℝ) / 2) x hx N hExt]
  exact four_Ioi_lower_of_halfRadialComparison hRadial x

end ProbabilityTheory.StockYogo7943EvenWeight

#print axioms ProbabilityTheory.StockYogo7943EvenWeight.centralTwo_Ioi
#print axioms ProbabilityTheory.StockYogo7943EvenWeight.noncentralChiSquared_four_Ioi_lintegral
#print axioms ProbabilityTheory.StockYogo7943EvenWeight.integral_halfWeight_mul_halfDensityTerm
#print axioms ProbabilityTheory.StockYogo7943EvenWeight.four_Ioi_lower_of_halfRadialComparison

#print axioms ProbabilityTheory.StockYogo7943EvenWeight.integral_weighted_finite_sum
#print axioms ProbabilityTheory.StockYogo7943EvenWeight.four_witness_of_radial_exterior_arithmetic
