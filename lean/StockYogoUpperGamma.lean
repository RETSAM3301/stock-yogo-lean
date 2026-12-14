import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite upper incomplete gamma formula for integer shape. -/

namespace ProbabilityTheory.StockYogo7943

open Filter Set MeasureTheory
open scoped Topology

private def tailPoly (n : ℕ) (x : ℝ) : ℝ :=
  match n with
  | 0 => 1
  | n + 1 => ((n : ℝ) + 1) * tailPoly n x + x ^ (n + 1)

private lemma hasDerivAt_tailPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (tailPoly n) (tailPoly n x - x ^ n) x := by
  induction n with
  | zero => simpa [tailPoly] using hasDerivAt_const x (1 : ℝ)
  | succ n ih =>
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ (n + 1)) (((n : ℝ) + 1) * x ^ n) x := by
      simpa using (hasDerivAt_id x).fun_pow (n+1)
    have h := (ih.const_mul ((n : ℝ) + 1)).add hp
    have he : ((n : ℝ) + 1) * (tailPoly n x - x^n) + ((n : ℝ) + 1) * x^n =
        tailPoly (n+1) x - x^(n+1) := by
      simp only [tailPoly]
      ring
    rw [← he]
    simpa only [tailPoly, Pi.add_def] using h

private lemma hasDerivAt_tailPrimitive (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -(tailPoly n y * Real.exp (-y))) (Real.exp (-x) * x ^ n) x := by
  have hg : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := by
      exact (hasDerivAt_id x).neg
    simpa [mul_comm] using hneg.exp
  have hh := ((hasDerivAt_tailPoly n x).mul hg).neg
  have he : -((tailPoly n x - x ^ n) * Real.exp (-x) + tailPoly n x * -Real.exp (-x)) =
      Real.exp (-x) * x ^ n := by ring
  simpa only [Pi.neg_def, Pi.mul_def, he] using hh

private lemma tailPrimitive_tendsto (n : ℕ) :
    Tendsto (fun x : ℝ ↦ tailPoly n x * Real.exp (-x)) atTop (𝓝 0) := by
  induction n with
  | zero =>
    simpa [tailPoly] using Real.tendsto_exp_neg_atTop_nhds_zero
  | succ n ih =>
    have h := (tendsto_const_nhds (x := ((n : ℝ) + 1))).mul ih
    have hh := h.add (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n+1))
    simpa only [tailPoly, add_mul, mul_assoc, mul_zero, zero_add] using hh

private lemma tailPoly_eq_factorial_sum (n : ℕ) (x : ℝ) :
    tailPoly n x = (n.factorial : ℝ) * ∑ j ∈ Finset.range (n + 1), x ^ j / (j.factorial : ℝ) := by
  induction n with
  | zero => simp [tailPoly]
  | succ n ih =>
    rw [tailPoly, Finset.sum_range_succ, ih]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hn : ((n : ℝ) + 1) * (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hn, Nat.factorial_ne_zero]

/-- The exponentially weighted monomial is integrable above any nonnegative cutoff. -/
theorem integrableOn_exp_neg_mul_pow_Ioi (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ n) (Ioi t) := by
  apply integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hasDerivAt_tailPrimitive n x)
  · intro x hx
    exact mul_nonneg (Real.exp_nonneg _) (pow_nonneg (ht.trans hx.le) _)
  · simpa only [neg_zero, Pi.neg_def] using (tailPrimitive_tendsto n).neg

/-- Finite upper incomplete gamma formula for a natural exponent. -/
theorem integral_exp_neg_mul_pow_Ioi (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (∫ x : ℝ in Ioi t, Real.exp (-x) * x ^ n) =
      Real.exp (-t) * (n.factorial : ℝ) *
        (∑ j ∈ Finset.range (n + 1), t ^ j / (j.factorial : ℝ)) := by
  have hp (x : ℝ) (hx : x ∈ Ioi t) : 0 ≤ Real.exp (-x) * x^n :=
    mul_nonneg (Real.exp_nonneg _) (pow_nonneg (ht.trans hx.le) _)
  have hLim : Tendsto (fun x : ℝ ↦ -(tailPoly n x * Real.exp (-x))) atTop (𝓝 0) := by
    simpa only [neg_zero, Pi.neg_def] using (tailPrimitive_tendsto n).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ ↦ hasDerivAt_tailPrimitive n x) hp hLim,
    tailPoly_eq_factorial_sum, zero_sub, neg_neg]
  ring

end ProbabilityTheory.StockYogo7943

#print axioms ProbabilityTheory.StockYogo7943.integrableOn_exp_neg_mul_pow_Ioi
#print axioms ProbabilityTheory.StockYogo7943.integral_exp_neg_mul_pow_Ioi
