module

public import HeineShephard.Planar.SmoothingKernel
public import HeineShephard.Scaling.Density
public import Mathlib.MeasureTheory.Group.IntegralConvolution

/-! Smoothing exactly converts the exponential kernel energy into an L² norm. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Scaling Spectral
open scoped BoundedContinuousFunction
variable (μ : Measure ℝ) [IsFiniteMeasure μ]

private def test (p : ℝ × ℝ) (t : ℝ) := ψ (t-p.1) * ψ (t-p.2)

private theorem test_int :
    Integrable (Function.uncurry test) ((μ.prod μ).prod volume) := by
  refine (ψ_product (μ.prod μ) measurable_fst).mono' ?_ (.of_forall fun p => ?_)
  · exact ((measurable_ψ.comp (measurable_snd.sub (measurable_fst.comp measurable_fst))).mul
      (measurable_ψ.comp (measurable_snd.sub (measurable_snd.comp measurable_fst)))).aestronglyMeasurable
  · simp only [Function.uncurry,test,norm_mul,Real.norm_eq_abs,abs_of_nonneg (ψ_nonneg _)]
    exact mul_le_of_le_one_right (ψ_nonneg _) (ψ_le_one _)

private theorem integral_test (t : ℝ) :
    (∫ p, test p t ∂μ.prod μ) = smoothed μ t ^ 2 := by
  rw [sq,smoothed]
  exact integral_prod_mul (fun x => ψ (t-x)) (fun x => ψ (t-x))

theorem smoothed_mem : MemLp (smoothed μ) 2 volume := by
  apply (memLp_two_iff_integrable_sq (smoothed_int μ).1).mpr
  simp_rw [← integral_test]
  exact (test_int μ).integral_prod_right

theorem scalar_sqNorm : scalar μ = 4 * sqNorm (smoothed μ) := by
  rw [sqNorm]
  simp_rw [← integral_test]
  rw [← integral_integral_swap (test_int μ)]
  have h (p : ℝ × ℝ) : (∫ t, test p t) = cornerKernel p.1 p.2 / 4 := ψ_pair _ _
  have hi : Integrable (fun p : ℝ × ℝ => cornerKernel p.1 p.2) (μ.prod μ) := by
    refine (integrable_const (1:ℝ)).mono' (by unfold cornerKernel; fun_prop) (.of_forall fun _ => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (cornerKernel_pos _ _)]
    exact cornerKernel_le_one _ _
  simp_rw [h,integral_div,integral_prod _ hi]
  rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  rfl

theorem density_smoothed : density (smoothed μ) = μ ∗ H := by
  let := density_finite (smoothed_int μ)
  suffices asFinite (density (smoothed μ)) = asFinite (μ ∗ H) from
    congrArg (fun ν : FiniteMeasure ℝ => (ν : Measure ℝ)) this
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  have hh : Integrable (Function.uncurry (fun x t => ψ (t-x) * f t)) (μ.prod volume) := by
    refine ((ψ_product μ measurable_id).mul_const ‖f‖).mono' ?_ (.of_forall fun p => ?_)
    · exact ((measurable_ψ.comp (measurable_snd.sub measurable_fst)).mul
        (f.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
    · rw [Function.uncurry,norm_mul,Real.norm_eq_abs,abs_of_nonneg (ψ_nonneg _)]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (ψ_nonneg _)
  simp only [asFinite,FiniteMeasure.toMeasure_mk]
  rw [density_integral (smoothed_int μ) (.of_forall (smoothed_nonneg μ)),
    MeasureTheory.integral_conv (f.integrable _)]
  simp_rw [smoothed,← integral_mul_const]
  rw [← integral_integral_swap hh]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change (∫ t, ψ (t-x)*f t) = ∫ y, f (x+y) ∂density ψ
  rw [density_integral ψ_int (.of_forall ψ_nonneg),
    ← integral_add_right_eq_self (fun t => ψ (t-x)*f t) x]
  simp only [add_sub_cancel_right,add_comm x]

theorem sqNorm_density {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hp : ∀ᵐ x, 0 ≤ f x) (hq : ∀ᵐ x, 0 ≤ g x) (he : density f = density g) :
    sqNorm f = sqNorm g := by
  have hm := (withDensity_eq_iff_of_sigmaFinite hf.aemeasurable.ennreal_ofReal
    hg.aemeasurable.ennreal_ofReal).mp he
  apply integral_congr_ae
  filter_upwards [hp,hq,hm] with x h₁ h₂ h₃
  have ht := congrArg ENNReal.toReal h₃
  rw [ENNReal.toReal_ofReal h₁,ENNReal.toReal_ofReal h₂] at ht
  rw [ht]

end HeineShephard.Interaction
