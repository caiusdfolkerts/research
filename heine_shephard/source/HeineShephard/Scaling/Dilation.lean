module

public import HeineShephard.Scaling.Intervals

/-! # Dilation of convolution profiles -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter

namespace HeineShephard.Scaling
open Spectral
variable {a b t : ℝ} {f g : ℝ → ℝ}

def dilate (t : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (t⁻¹ * x)

theorem sq_dilate (ht : 0 < t) (f : ℝ → ℝ) : sqNorm (dilate t f) = t * sqNorm f := by
  simpa only [smul_eq_mul,abs_of_pos ht,sqNorm,dilate] using Measure.integral_comp_inv_mul_left
    (fun x => (f x)^2) t

theorem conv_dilate (ht : 0 < t) (f g : ℝ → ℝ) :
    conv (dilate t f) (dilate t g) = t • dilate t (conv f g) := by
  funext x
  simpa only [smul_eq_mul,abs_of_pos ht,Pi.smul_apply,dilate,conv,mul_sub] using
    Measure.integral_comp_inv_mul_left (fun y => f y * g (t⁻¹*x - y)) t

theorem window_dilate (ht : 0 < t) (hf : Window (-a) a f) :
    Window (-(t*a)) (t*a) (dilate t f) := by
  have hp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_pos.mpr ht).ne'
  refine ⟨?_, ?_⟩
  · have hm : AEStronglyMeasurable (dilate t f) volume :=
      hf.mem.aestronglyMeasurable.comp_quasiMeasurePreserving hp
    exact (memLp_two_iff_integrable_sq hm).mpr
      (hf.mem.integrable_sq.comp_mul_left' (inv_pos.mpr ht).ne')
  filter_upwards [hp.ae hf.supp] with x hx h
  apply hx
  intro hh
  refine h ⟨?_,?_⟩
  · have h₁ : -a ≤ t⁻¹ * x := hh.1
    simpa only [mul_neg] using (le_inv_mul_iff₀ ht).mp h₁
  · exact (inv_mul_le_iff₀ ht).mp hh.2

theorem Λ_hom_le (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    t * Λ a b ≤ Λ (t*a) (t*b) := by
  rw [mul_comm, ← le_div_iff₀ ht]
  refine Λ_le ha hb fun f g hf hg => ?_
  have h := conv_le_Λ (mul_pos ht ha) (mul_pos ht hb)
    (window_dilate ht (unit_mem hf)) (window_dilate ht (unit_mem hg))
  rw [conv_dilate ht, sqNorm_scale, sq_dilate ht, sq_dilate ht, sq_dilate ht,
    show sqNorm f = 1 from hf.2.2.2, show sqNorm g = 1 from hg.2.2.2] at h
  rw [le_div_iff₀ ht]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
  linarith

theorem Λ_hom (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) : Λ (t*a) (t*b) = t * Λ a b := by
  have h := Λ_hom_le (mul_pos ht ha) (mul_pos ht hb) (inv_pos.mpr ht)
  rw [inv_mul_cancel_left₀ ht.ne', inv_mul_cancel_left₀ ht.ne', inv_mul_le_iff₀ ht] at h
  exact le_antisymm h (Λ_hom_le ha hb ht)

end HeineShephard.Scaling

