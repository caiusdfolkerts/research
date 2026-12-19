module

public import HeineShephard.Planar.InteractionUpper

/-! A lower bound by interval overlap. This also proves the required concentration estimate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Real
variable {L R : ℝ}

theorem interval_domination (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (-L) L) (R : ℝ) :
    scale (μ.real univ) (interval (R-L)) ≤ μ ∗ interval R := by
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [scale,smul_apply,smul_eq_mul,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
    mul_comm,← lintegral_const,← lintegral_indicator_one (μ := μ ∗ interval R) hS,Measure.lintegral_conv (by fun_prop)]
  apply lintegral_mono_ae
  filter_upwards [hs] with x hx
  change interval (R-L) S ≤ ∫⁻ y, S.indicator 1 ((fun y => x+y) y) ∂interval R
  have ht : MeasurableSet ((fun y : ℝ => x+y) ⁻¹' S) := hS.preimage (by fun_prop)
  simp only [← Set.indicator_comp_right,Pi.one_comp]
  rw [lintegral_indicator_one ht,interval,interval,Measure.restrict_apply hS,
    Measure.restrict_apply ht,← measure_preimage_add volume x (S ∩ Icc (-(R-L)) (R-L))]
  apply measure_mono
  rintro y ⟨hy,hh⟩
  change x+y ∈ Icc (-(R-L)) (R-L) at hh
  exact ⟨hy,⟨by linarith [hx.2,hh.1],by linarith [hx.1,hh.2]⟩⟩

theorem box_domination (hL : 0 < L) (hR : 0 < R) :
    scale (M L * factor R) (interval (R-L)) ≤ μBox L ∗ μBox R := by
  have hs : ∀ᵐ x ∂μBox L, x ∈ Icc (-L) L :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  have ht := interval_domination (μBox L) hs R
  rw [μBox_mass hL,scale] at ht
  change scale (M L * factor R) (interval (R-L)) ≤ μBox L ∗ (ENNReal.ofReal (factor R) • interval R)
  rw [scale,mul_comm (M L),ENNReal.ofReal_mul (factor_pos hR).le,← smul_smul,Measure.conv_smul_right]
  apply Measure.le_iff.mpr
  intro S _
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right (ht S) _

def overlapRatio (L R : ℝ) := (R-L-1+exp (-(R-L))) / (R-1+exp (-R))

theorem box_ratio_lower (hL : 0 < L) (hR : L < R) (hp : 0 < eBox R) :
    M L ^ 2 * overlapRatio L R ≤ J (eBox L) (eBox R) / eBox R := by
  have hr := hL.trans hR
  have hl := scalar_mono (box_domination hL hr)
  rw [scalar_scale _ (mul_nonneg (M_pos hL).le (factor_pos hr).le),
    interval_scalar (sub_pos.mpr hR)] at hl
  have hh := (μBox_allowed hL).lower (μBox_allowed hr)
  rw [box_scalar hL,box_scalar hr] at hh
  apply (le_div_iff₀ hp).mpr
  refine le_trans (le_of_eq ?_) (hl.trans hh)
  have hpos : 0 < R-1+exp (-R) := by
    rw [eBox] at hp
    exact (div_pos_iff_of_pos_right (by have := sh_pos hr; positivity : 0 < 2*sinh (R/2)^2)).mp hp
  rw [overlapRatio,eBox,factor]
  field_simp [hpos.ne,(sh_pos hr).ne']
  ring

theorem overlap_limit (L : ℝ) : Tendsto (overlapRatio L) atTop (𝓝 1) := by
  have he (c : ℝ) : Tendsto (fun R : ℝ => exp (-(R-c))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (show Tendsto (fun R : ℝ => R-c) atTop atTop from tendsto_atTop.2 fun x =>
        (eventually_ge_atTop (x+c)).mono fun R hR => by linarith))
  have hr : Tendsto (fun R : ℝ => R / R) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun R hR => (div_self hR.ne').symm)
  have hm (c : ℝ) : Tendsto (fun R : ℝ => c / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have ht (c : ℝ) : Tendsto (fun R : ℝ => (R-c-1+exp (-(R-c))) / R) atTop (𝓝 1) := by
    simpa only [id_eq,sub_div,add_div,sub_zero,add_zero] using
      ((hr.sub (hm c)).sub (hm 1)).add ((he c).div_atTop tendsto_id)
  have h₀ := ht 0
  simp only [sub_zero] at h₀
  have hh := (ht L).div h₀ one_ne_zero
  rw [div_one] at hh
  exact hh.congr' ((eventually_gt_atTop 0).mono fun R hR =>
    div_div_div_cancel_right₀ hR.ne' _ _)

end HeineShephard.Interaction
