module

public import HeineShephard.Planar.BoxEnergy

/-! Endpoint limits for the box energy parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Real
variable {L : ℝ}

theorem μBox_support (L : ℝ) : ∀ᵐ x ∂μBox L, x ∈ Icc (-L) L :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

theorem eBox_sandwich (hL : 0 < L) :
    exp (-L) * M L ^ 2 ≤ eBox L ∧ eBox L ≤ M L ^ 2 := by
  have lo (x : ℝ) (hx : x ∈ Icc (-L) L) :
      M L * exp (-L) ≤ ∫ y, cornerKernel x y ∂μBox L := by
    have hi := integral_mono_ae (integrable_const (exp (-L))) (integrable_cornerKernel (μBox L) x)
    rw [integral_const,smul_eq_mul,μBox_mass hL] at hi
    apply hi
    filter_upwards [μBox_support L] with y hy
    apply exp_le_exp.mpr
    have hh := abs_le.mpr (show -(2*L) ≤ x-y ∧ x-y ≤ 2*L from
      ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩)
    linarith
  have up (x : ℝ) : (∫ y, cornerKernel x y ∂μBox L) ≤ M L := by
    have hi := integral_mono (integrable_cornerKernel (μBox L) x)
      (integrable_const 1) (cornerKernel_le_one x)
    rwa [integral_const,smul_eq_mul,mul_one,μBox_mass hL] at hi
  have hlo := integral_mono_ae (integrable_const (M L*exp (-L))) (integral_potential (μBox L) (μBox L))
    ((μBox_support L).mono lo)
  have hup := integral_mono (integral_potential (μBox L) (μBox L)) (integrable_const (M L)) up
  rw [integral_const,smul_eq_mul,μBox_mass hL] at hlo hup
  rw [← box_scalar hL,scalar,pairing]
  constructor <;> linarith only [hlo,hup]

theorem eBox_pos (hL : 0 < L) : 0 < eBox L :=
  (mul_pos (exp_pos _) (sq_pos_of_pos (M_pos hL))).trans_le (eBox_sandwich hL).1

theorem M_zero : Tendsto M (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => x/2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [zero_div] using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)
        from nhdsWithin_le_nhds).div_const (2:ℝ)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact half_pos hx
  have hs := (hasDerivAt_sinh 0).tendsto_slope_zero_right.comp h
  simp only [Function.comp_def,zero_add,sinh_zero,sub_zero,smul_eq_mul,cosh_zero] at hs
  have hm := hs.inv₀ one_ne_zero
  rw [inv_one] at hm
  apply hm.congr
  intro L
  rw [mul_inv_rev,inv_inv,M,div_eq_mul_inv L (2*sinh (L/2)),mul_inv_rev]
  ring

theorem eBox_zero : Tendsto eBox (𝓝[>] 0) (𝓝 1) := by
  have h₁ : Tendsto (fun L : ℝ => exp (-L) * M L ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun L : ℝ => exp (-L)) (𝓝[>] 0) (𝓝 (exp (-0))) :=
      (show Continuous (fun L : ℝ => exp (-L)) by fun_prop).continuousWithinAt
    simpa using h.mul (M_zero.pow 2)
  have h₂ : Tendsto (fun L : ℝ => M L ^ 2) (𝓝[>] 0) (𝓝 1) := by simpa using M_zero.pow 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
    ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).mono fun _ hx => (eBox_sandwich hx).1)
    ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).mono fun _ hx => (eBox_sandwich hx).2)

theorem M_top : Tendsto M atTop (𝓝 0) := by
  have he : Tendsto (fun L : ℝ => exp (-L)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hd : Tendsto (fun L : ℝ => 1 - exp (-L)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub he
  have hu : Tendsto (fun L : ℝ => L * exp (-L/2)) atTop (𝓝 0) := by
    convert! tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/2) one_half_pos using 1
    ext L
    rw [Real.rpow_one]
    congr 2
    ring
  have h := hu.div hd one_ne_zero
  rw [zero_div] at h
  apply h.congr
  intro L
  rw [Pi.div_apply,← sh_exp,M]
  exact mul_div_mul_right _ _ (exp_pos _).ne'

theorem eBox_top : Tendsto eBox atTop (𝓝 0) := by
  have ht : Tendsto (fun L => M L ^ 2) atTop (𝓝 0) := by simpa using M_top.pow 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    ((eventually_gt_atTop 0).mono fun _ hx => (eBox_pos hx).le)
    ((eventually_gt_atTop 0).mono fun _ hx => (eBox_sandwich hx).2)

end HeineShephard.Interaction
