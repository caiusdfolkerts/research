module

public import HeineShephard.Planar.Scalar

/-! A one-sided exponential probability kernel. Its autocorrelation is k/4. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Real

def ψ : ℝ → ℝ := (Iic (0:ℝ)).indicator (fun x => exp ((1/2)*x) / 2)

theorem measurable_ψ : Measurable ψ := Measurable.indicator (by fun_prop) measurableSet_Iic

theorem ψ_nonneg (x : ℝ) : 0 ≤ ψ x :=
  Set.indicator_nonneg (fun _ _ => by positivity) _

theorem ψ_le_one (x : ℝ) : ψ x ≤ 1 := by
  unfold ψ
  by_cases hx : x ∈ Iic (0:ℝ)
  · rw [indicator_of_mem hx]
    have h := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos one_half_pos.le hx)
    linarith
  · rw [indicator_of_notMem hx]; norm_num

theorem ψ_int : Integrable ψ :=
  IntegrableOn.integrable_indicator ((integrableOn_exp_mul_Iic one_half_pos 0).div_const (2:ℝ)) measurableSet_Iic

theorem integral_ψ : (∫ x, ψ x) = 1 := by
  rw [ψ,integral_indicator measurableSet_Iic,integral_div,integral_exp_mul_Iic one_half_pos]
  norm_num

theorem ψ_shift (x t : ℝ) : ψ (t-x) = cornerFeatureFn x t / 2 := by
  unfold ψ cornerFeatureFn
  by_cases h : t ≤ x
  · rw [indicator_of_mem (show t ∈ Iic x from h),
      indicator_of_mem (show t-x ∈ Iic (0:ℝ) from sub_nonpos.mpr h)]
    congr 2
    ring
  · rw [indicator_of_notMem (show t ∉ Iic x from h),
      indicator_of_notMem (show t-x ∉ Iic (0:ℝ) from mt sub_nonpos.mp h), zero_div]

theorem ψ_pair (x y : ℝ) :
    (∫ t, ψ (t-x) * ψ (t-y)) = cornerKernel x y / 4 := by
  have he (t : ℝ) : ψ (t-x)*ψ (t-y) = cornerFeatureFn x t * cornerFeatureFn y t / 4 := by
    rw [ψ_shift,ψ_shift]
    ring
  simp_rw [he,integral_div,integral_cornerFeatureFn_mul]

def H := (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (ψ x))

instance H_probability : IsProbabilityMeasure H := by
  refine ⟨?_⟩
  rw [H,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ψ_int (.of_forall ψ_nonneg),integral_ψ,ENNReal.ofReal_one]

theorem ψ_moment {a : ℝ} (ha : -1/2 < a) :
    slopeExponentialMoment H a = ENNReal.ofReal (1 / (1/2+a) / 2) := by
  have hp : 0 < 1/2+a := by linarith
  have he (x : ℝ) : ψ x * exp (a*x) =
      (Iic (0:ℝ)).indicator (fun t => exp ((1/2+a)*t) / 2) x := by
    by_cases hx : x ∈ Iic (0:ℝ)
    · rw [ψ,indicator_of_mem hx,indicator_of_mem hx,add_mul,exp_add]
      ring
    · rw [ψ,indicator_of_notMem hx,indicator_of_notMem hx,zero_mul]
  have hi := IntegrableOn.integrable_indicator
    ((integrableOn_exp_mul_Iic hp 0).div_const (2:ℝ)) measurableSet_Iic
  rw [slopeExponentialMoment,H,lintegral_withDensity_eq_lintegral_mul volume
    measurable_ψ.ennreal_ofReal (by fun_prop)]
  simp only [Pi.mul_apply,← ENNReal.ofReal_mul (ψ_nonneg _),he]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun x => Set.indicator_nonneg (fun _ _ => by positivity) x),
    integral_indicator measurableSet_Iic,integral_div,integral_exp_mul_Iic hp,mul_zero,exp_zero]

def smoothed (μ : Measure ℝ) (t : ℝ) := ∫ x, ψ (t-x) ∂μ

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem smoothed_nonneg (t : ℝ) : 0 ≤ smoothed μ t := integral_nonneg fun _ => ψ_nonneg _

theorem ψ_integrable (t : ℝ) : Integrable (fun x => ψ (t-x)) μ :=
  (integrable_const (1 : ℝ)).mono'
    (measurable_ψ.comp (by fun_prop : Measurable (fun x => t-x))).aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (ψ_nonneg _)]; exact ψ_le_one _)

theorem ψ_product {X : Type} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {z : X → ℝ} (hz : Measurable z) :
    Integrable (fun p : X × ℝ => ψ (p.2-z p.1)) (ν.prod volume) := by
  apply (integrable_prod_iff
    (measurable_ψ.comp (measurable_snd.sub (hz.comp measurable_fst))).aestronglyMeasurable).mpr
  constructor
  · exact .of_forall fun x => ψ_int.comp_sub_right (z x)
  · change Integrable (fun x => ∫ y : ℝ, ‖ψ (y-z x)‖) ν
    simp only [Real.norm_eq_abs,abs_of_nonneg (ψ_nonneg _),sub_eq_add_neg,
      integral_add_right_eq_self,integral_ψ]
    exact integrable_const _

theorem smoothed_int : Integrable (smoothed μ) := (ψ_product μ measurable_id).integral_prod_right

theorem integral_smoothed : (∫ t, smoothed μ t) = μ.real univ := by
  unfold smoothed
  erw [← integral_integral_swap (f := fun x t => ψ (t-x)) (ψ_product μ measurable_id)]
  simp only [sub_eq_add_neg,integral_add_right_eq_self,integral_ψ,integral_const,
    smul_eq_mul,mul_one]

end HeineShephard.Interaction
