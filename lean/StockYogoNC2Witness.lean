import StockYogoNC2
import StockYogoRadialTwo
import StockYogoTwoArithmetic

namespace ProbabilityTheory.StockYogo7943
open MeasureTheory Set
open scoped NNReal
noncomputable section

/-- One-sided finite Poisson/gamma bound against the actual law, in half units. -/
theorem k2_survival_lower (δ : ℝ≥0) (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    Real.exp (-(x + (δ:ℝ)/2)) *
      (∑ j ∈ Finset.range N, ((δ:ℝ)/2)^j / (j.factorial:ℝ) *
        ∑ k ∈ Finset.range (j+1), x^k / (k.factorial:ℝ)) ≤
        1 - cdf (noncentralChiSquared 2 δ) (2*x) := by
  let g := (Ioi x).indicator (fun _ : ℝ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator measurableSet_Ioi
  have h0 : ∀ u, 0 ≤ g u := by
    intro u
    by_cases hu : u ∈ Ioi x <;> simp [g, hu]
  have h1 : ∀ u, g u ≤ 1 := by
    intro u
    by_cases hu : u ∈ Ioi x <;> simp [g, hu]
  have heq (u:ℝ) : g (u/2) = (Ioi (2*x)).indicator (fun _ => (1:ℝ)) u := by
    have h : u/2 ∈ Ioi x ↔ u ∈ Ioi (2*x) := by
      simp only [mem_Ioi]
      constructor <;> intro h <;> linarith
    simp only [g, Set.indicator, h]
  have hc := NC2.lower_integral δ N g hg h0 h1
  simp_rw [heq] at hc
  rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
    ← show (Iic (2*x))ᶜ = Ioi (2*x) from compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real] at hc
  rw [← integral_radial_two_indicator _ x hx N]
  exact hc

/-- The k = 2 lower-threshold CDF inequality, with fixed noncentrality 3.218. -/
theorem k2_fixed_cdf_lt :
    cdf (noncentralChiSquared 2 (1609 / 500)) (1651 / 125) < (19 / 20 : ℝ) := by
  have hu := k2_survival_lower (1609/500) (1651/250) (by norm_num) 9
  have he : ((↑(1609/500:ℝ≥0) : ℝ) / 2) = (1609/1000:ℝ) := by norm_num
  rw [he, show (2 : ℝ) * (1651 / 250) = 1651 / 125 by norm_num] at hu
  linarith only [(two_real_survival_certificate 9 (by norm_num)).trans_le hu]

end
end ProbabilityTheory.StockYogo7943
#print axioms ProbabilityTheory.StockYogo7943.k2_fixed_cdf_lt

