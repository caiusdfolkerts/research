module

public import HeineShephard.Factor.KernelGeometry
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The angular Fourier–Laplace transform

The phase has positive sign. Compact support guarantees absolute
integrability for every complex frequency. The transform of a
convolution then follows by Fubini.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral

open MeasureTheory Set Filter
open scoped ComplexConjugate

namespace Factor

def phase (w : ℂ) (t : ℝ) : ℂ := Complex.exp (Complex.I * w * t)

@[fun_prop] theorem continuous_phase (w : ℂ) : Continuous (phase w) := by
  unfold phase
  fun_prop

@[simp] theorem phase_zero (t : ℝ) : phase 0 t = 1 := by simp [phase]

@[simp] theorem phase_at_zero (w : ℂ) : phase w 0 = 1 := by simp [phase]

theorem phase_neg (w : ℂ) (x : ℝ) : phase w (-x) = phase (-w) x := by simp [phase]

theorem phase_cocycle (w : ℂ) (x t : ℝ) : phase w t * phase w (x - t) = phase w x := by
  rw [phase, phase, phase, ← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

theorem phase_conj (w : ℂ) (x : ℝ) : phase (-conj w) x = conj (phase w x) := by
  simp [phase, ← Complex.exp_conj]

theorem phase_bound {w : ℂ} {x : ℝ} (hw : 0 ≤ w.im) (hx : 0 ≤ x) : ‖phase w x‖ ≤ 1 := by
  rw [phase, Complex.norm_exp, Real.exp_le_one_iff]
  simpa [Complex.mul_re] using mul_nonneg hw hx

def modulate (w : ℂ) (f : ℝ → ℝ) (t : ℝ) : ℂ := phase w t * (f t : ℂ)

theorem integrable_modulate {f : ℝ → ℝ} (hf : Integrable f) {a b : ℝ}
    (hs : ∀ᵐ x : ℝ, x ∉ Icc a b → f x = 0) (w : ℂ) : Integrable (modulate w f) := by
  have hi : IntegrableOn (modulate w f) (Icc a b) :=
    IntegrableOn.continuousOn_mul (continuous_phase w).continuousOn hf.ofReal.integrableOn isCompact_Icc
  refine hi.integrable_of_ae_notMem_eq_zero ?_
  filter_upwards [hs] with t ht h
  simp [modulate, ht h]

theorem hat_conv {f g : ℝ → ℝ} (w : ℂ)
    (hf : Integrable (modulate w f)) (hg : Integrable (modulate w g)) :
    hat (conv f g) w = hat f w * hat g w := by
  have e : (∫ x : ℝ, ∫ t : ℝ, modulate w f t * modulate w g (x - t)) = hat f w * hat g w :=
    integral_convolution (ContinuousLinearMap.mul ℂ ℂ) hf hg
  rw [← e]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change phase w x * ((∫ t : ℝ, f t * g (x - t) : ℝ) : ℂ) = _
  rw [← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [modulate, Complex.ofReal_mul]
  rw [mul_mul_mul_comm (phase w t), phase_cocycle]

theorem hat_neg_reflect (f : ℝ → ℝ) (w : ℂ) :
    hat (fun x => f (-x)) w = hat f (-w) := by
  change (∫ x : ℝ, phase w x * (f (-x) : ℂ)) = _
  rw [← integral_neg_eq_self (fun x => phase w x * (f (-x) : ℂ))]
  simp only [neg_neg, phase_neg]
  rfl

theorem hat_conj (f : ℝ → ℝ) (w : ℂ) : hat f (-conj w) = conj (hat f w) := by
  change (∫ t, phase (-conj w) t * (f t : ℂ)) = conj (∫ t, phase w t * (f t : ℂ))
  simp only [← integral_conj, phase_conj, map_mul, Complex.conj_ofReal]

theorem hat_zero (f : ℝ → ℝ) : hat f 0 = (∫ t, f t : ℝ) := hat_freq_zero f

theorem integrable_uniform (w : ℂ) : Integrable (modulate w uniform) := by
  apply integrable_modulate uniform_integrable (a := -1) (b := 1)
  exact Eventually.of_forall fun t ht => indicator_of_notMem ht _

theorem hat_uniform (w : ℂ) (hw : w ≠ 0) :
    hat uniform w = (Real.sqrt 2 : ℂ) * (Complex.sin w / w) := by
  have he : modulate w uniform =
      box.indicator (fun x => phase w x * (Real.sqrt 2 : ℂ)⁻¹) := by
    funext t
    by_cases ht : t ∈ box <;> simp [modulate, uniform, ht]
  change (∫ x, modulate w uniform x) = _
  rw [he, integral_indicator box_measurable, box, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), intervalIntegral.integral_mul_const]
  unfold phase
  rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero hw), Complex.sin]
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (by positivity : 0 < Real.sqrt 2)
  simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_one, mul_neg, neg_mul, mul_comm Complex.I w]
  field_simp [Complex.I_ne_zero]
  ring_nf
  simp only [hs, Complex.I_sq]
  ring

end Factor

theorem hat_kernel_zero (w : ℂ) (hw : w ≠ 0) :
    hat (kernel 0) w = 2 * (Complex.sin w / w) ^ 2 := by
  rw [kernel, conv_congr profile_zero_ae profile_zero_ae,
    Factor.hat_conv w (Factor.integrable_uniform w) (Factor.integrable_uniform w),
    Factor.hat_uniform w hw, ← sq, mul_pow]
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [hs]

end HeineShephard.Spectral
