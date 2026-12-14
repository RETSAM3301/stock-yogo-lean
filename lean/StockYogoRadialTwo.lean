import StockYogoUpperGamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite integer-Gamma conversion for the two-dimensional radial proof. -/

namespace ProbabilityTheory.StockYogo7943

open Set MeasureTheory

theorem integral_radial_two_truncation (l t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    (∫ x : ℝ in Ioi t,
      Real.exp (-(x + l)) * ∑ j ∈ Finset.range N, (l * x)^j / (j.factorial : ℝ)^2) =
    Real.exp (-(t + l)) * ∑ j ∈ Finset.range N,
      (l^j / (j.factorial : ℝ)) *
        (∑ k ∈ Finset.range (j+1), t^k / (k.factorial : ℝ)) := by
  let c (j : ℕ) : ℝ := l ^ j / (j.factorial : ℝ) ^ 2
  let g (j : ℕ) (x : ℝ) := c j * (Real.exp (-x) * x^j)
  have hInt (j : ℕ) : IntegrableOn (g j) (Ioi t) :=
    (integrableOn_exp_neg_mul_pow_Ioi t ht j).const_mul _
  have hPoint (x : ℝ) :
      Real.exp (-(x + l)) * (∑ j ∈ Finset.range N, (l*x)^j/(j.factorial : ℝ)^2) =
        Real.exp (-l) * ∑ j ∈ Finset.range N, g j x := by
    rw [neg_add, add_comm (-x) (-l), Real.exp_add, mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow]
    unfold g c
    ring
  simp_rw [hPoint]
  rw [integral_const_mul, integral_finsetSum _ (fun j _ ↦ hInt j)]
  have hTerm (j : ℕ) :
      (∫ x : ℝ in Ioi t, g j x) = Real.exp (-t) *
        ((l ^ j / (j.factorial : ℝ)) *
          ∑ k ∈ Finset.range (j+1), t^k / (k.factorial : ℝ)) := by
    unfold g c
    rw [integral_const_mul, integral_exp_neg_mul_pow_Ioi t ht j]
    have hj : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  simp_rw [hTerm]
  rw [← Finset.mul_sum, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The exact form obtained by choosing the upper-tail indicator as the test
function in the radial finite lower bound. -/
theorem integral_radial_two_indicator (l t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    (∫ x : ℝ in Ioi (0 : ℝ),
      (Ioi t).indicator (fun _ : ℝ ↦ (1 : ℝ)) x * Real.exp (-(x + l)) *
        (∑ j ∈ Finset.range N, (l * x)^j / (j.factorial : ℝ)^2)) =
    Real.exp (-(t + l)) * ∑ j ∈ Finset.range N,
      (l^j / (j.factorial : ℝ)) *
        (∑ k ∈ Finset.range (j+1), t^k / (k.factorial : ℝ)) := by
  let H (x : ℝ) := Real.exp (-(x + l)) *
      ∑ j ∈ Finset.range N, (l * x)^j / (j.factorial : ℝ)^2
  have he (x : ℝ) :
      (Ioi t).indicator (fun _ : ℝ ↦ (1 : ℝ)) x * Real.exp (-(x + l)) *
        (∑ j ∈ Finset.range N, (l * x)^j / (j.factorial : ℝ)^2) =
      (Ioi t).indicator H x := by
    by_cases hx : x ∈ Ioi t
    · simp [indicator_of_mem hx, H]
    · simp [indicator_of_notMem hx]
  simp_rw [he]
  have hsub : Ioi t ⊆ Ioi (0 : ℝ) := fun _ hx ↦ lt_of_le_of_lt ht hx
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr hsub]
  exact integral_radial_two_truncation l t ht N

end ProbabilityTheory.StockYogo7943

#print axioms ProbabilityTheory.StockYogo7943.integral_radial_two_truncation
#print axioms ProbabilityTheory.StockYogo7943.integral_radial_two_indicator
