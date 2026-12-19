module

public import HeineShephard.Spectral.Normalized
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Evenization by the pointwise quadratic mean of the two
reflections. It preserves the L² normalization and increases every
autocorrelation. Only one member of the maximizing pair needs to be
changed here. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace HeineShephard.Spectral

def symmetrize (f : ℝ → ℝ) (x : ℝ) :=
  Real.sqrt (((f x)^2 + (f (-x))^2) / 2)

theorem symmetrize_even (f : ℝ → ℝ) (x : ℝ) : symmetrize f (-x) = symmetrize f x := by
  simp [symmetrize,add_comm]

theorem symmetrize_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ symmetrize f x := Real.sqrt_nonneg _

theorem symmetrize_sq (f : ℝ → ℝ) (x : ℝ) :
    (symmetrize f x)^2 = ((f x)^2 + (mirror f x)^2) / 2 := Real.sq_sqrt (by positivity)

theorem two_point (f : ℝ → ℝ) (x y : ℝ) :
    f x * f y + mirror f x * mirror f y ≤ 2 * (symmetrize f x * symmetrize f y) := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num)
    (mul_nonneg (symmetrize_nonneg _ _) (symmetrize_nonneg _ _)))
  rw [mul_pow (2:ℝ),mul_pow (symmetrize f x),symmetrize_sq,symmetrize_sq]
  linarith [sq_nonneg (f x * mirror f y - f y * mirror f x)]

variable {a b : ℝ} {f g : ℝ → ℝ}

theorem Window.symmetrized (hf : Window (-a) a f) :
    Window (-a) a (symmetrize f) := by
  have hm := hf.mirror_box
  have hi : Integrable (fun x => ((f x)^2 + (mirror f x)^2) / 2) :=
    (hf.mem.integrable_sq.add hm.mem.integrable_sq).div_const _
  refine ⟨(memLp_two_iff_integrable_sq ?_).mpr ?_,?_⟩
  · exact hi.aemeasurable.sqrt.aestronglyMeasurable
  · simpa only [symmetrize_sq] using hi
  · filter_upwards [hf.supp,hm.supp] with x hx hy h
    have he : f (-x) = 0 := hy h
    simp [symmetrize,hx h,he]

theorem Window.symmetrized_sqNorm (hf : Window (-a) a f) :
    sqNorm (symmetrize f) = sqNorm f := by
  have he : sqNorm (mirror f) = sqNorm f := integral_neg_eq_self (fun x => f x ^ 2) volume
  unfold sqNorm at *
  simp_rw [symmetrize_sq]
  rw [integral_div,integral_add hf.mem.integrable_sq hf.mirror_box.mem.integrable_sq,he]
  ring

theorem unit_symmetrized (hf : UnitProfile a f) : UnitProfile a (symmetrize f) :=
  ⟨(unit_mem hf).symmetrized.mem,Eventually.of_forall (symmetrize_nonneg f),
    (unit_mem hf).symmetrized.supp,(unit_mem hf).symmetrized_sqNorm.trans hf.2.2.2⟩

theorem corr_mirror (f : ℝ → ℝ) : corr (mirror f) = corr f := by
  rw [corr,mirror_involutive,conv_comm]
  rfl

theorem corr_nonneg (hf : ∀ᵐ x : ℝ, 0 ≤ f x) (t : ℝ) : 0 ≤ corr f t := by
  apply integral_nonneg_of_ae
  filter_upwards [hf,ae_reflect (ae_negate hf) t] with x hx hy
  exact mul_nonneg hx hy

theorem Window.corr_symmetrized (hf : Window (-a) a f) (t : ℝ) :
    corr f t ≤ corr (symmetrize f) t := by
  have he : corr f t + corr (mirror f) t ≤ 2 * corr (symmetrize f) t := by
    have h₁ := conv_integrable hf.mem hf.mirror_box.mem t
    have h₂ := conv_integrable hf.mirror_box.mem hf.mirror_box.mirror_box.mem t
    have h₃ := conv_integrable hf.symmetrized.mem hf.symmetrized.mirror_box.mem t
    unfold corr conv
    rw [← integral_add h₁ h₂,← integral_const_mul]
    apply integral_mono (h₁.add h₂) (h₃.const_mul _)
    exact fun x => two_point f x (-(t-x))
  rw [corr_mirror] at he
  linarith

theorem unit_evenize (hf : UnitProfile a f) (hg : UnitProfile b g) :
    sqNorm (conv f g) ≤ sqNorm (conv f (symmetrize g)) := by
  have h₁ := unit_mem hf
  have h₂ := unit_mem hg
  rw [h₁.autocorrelation h₂,h₁.autocorrelation h₂.symmetrized]
  exact integral_mono (h₁.corr_mem.mem.integrable_mul h₂.corr_mem.mem)
    (h₁.corr_mem.mem.integrable_mul h₂.symmetrized.corr_mem.mem)
    (fun t => mul_le_mul_of_nonneg_left (h₂.corr_symmetrized t) (corr_nonneg hf.2.1 t))

end HeineShephard.Spectral
