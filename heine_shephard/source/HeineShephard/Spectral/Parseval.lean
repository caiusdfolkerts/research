module

public import HeineShephard.Spectral.Window

/-! Parseval for an arbitrary containing interval, with the same angular
frequency and positive Fourier phase as in the contour argument. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped FourierTransform

namespace HeineShephard.Spectral

def freq (T : ℝ) (j : ℤ) : ℝ := -2 * π * j / T

@[simp] theorem freq_zero (T : ℝ) : freq T 0 = 0 := by simp [freq]

variable {a b T : ℝ} {f g : ℝ → ℝ}

theorem support_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hab : a ≤ b) (hf : ∀ᵐ x : ℝ, x ∉ Icc a b → f x = 0) :
    (∫ x in a..b, f x) = ∫ x, f x := by
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_integral_of_ae_compl_eq_zero hf

theorem Window.hat_coeff (hf : Window a b f) (hab : a < b) (j : ℤ) :
    fourierCoeffOn hab (fun x => (f x : ℂ)) j =
      (b-a)⁻¹ • hat f (freq (b-a) j) := by
  rw [fourierCoeffOn_eq_integral,one_div,hat]
  congr 1
  have he (x : ℝ) : fourier (-j) (x : AddCircle (b-a)) =
      Complex.exp (Complex.I * (freq (b-a) j : ℂ) * x) := by
    rw [fourier_coe_apply,freq]
    congr 1
    push_cast
    ring
  simp_rw [he,smul_eq_mul]
  apply support_intervalIntegral hab.le
  filter_upwards [hf.supp] with x hx h
  simp [hx h]

theorem Window.parseval_on (hf : Window a b f) (hab : a < b) :
    HasSum (fun j => ‖hat f (freq (b-a) j)‖ ^ 2) ((b-a) * sqNorm f) := by
  have hLp : MemLp (fun x => (f x : ℂ)) 2 (volume.restrict (Ioc a b)) :=
    hf.mem.ofReal.restrict _
  have h := hasSum_sq_fourierCoeffOn hab hLp
  have hsq : (∫ x in a..b, ‖(f x:ℂ)‖ ^ 2) = sqNorm f := by
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    apply support_intervalIntegral hab.le
    filter_upwards [hf.supp] with x hx h
    simp [hx h]
  have hb := sub_ne_zero.mpr hab.ne'
  simp only [hf.hat_coeff hab, hsq, smul_eq_mul,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs] at h
  convert h.mul_left ((b-a)^2) using 1
  · ext j
    field_simp
  · field_simp

theorem Window.parseval (hf : Window a b f) (hT : 0 < T) (h : b-a ≤ T) :
    HasSum (fun j => ‖hat f (freq T j)‖ ^ 2) (T * sqNorm f) := by
  have hs := (hf.mono le_rfl (show b ≤ T+a by linarith)).parseval_on (by linarith)
  rwa [add_sub_cancel_right] at hs

theorem hat_as_fourier (f : ℝ → ℝ) (t : ℝ) :
    hat f t = 𝓕 (fun x => (f x:ℂ)) (-t / (2*π)) := by
  rw [Real.fourier_real_eq_integral_exp_smul,hat]
  apply integral_congr_ae
  refine Eventually.of_forall (fun x => ?_)
  dsimp only
  rw [smul_eq_mul,show -2 * π * x * (-t / (2*π)) = t*x by field_simp]
  push_cast
  ring_nf

theorem Window.hat_convolution (hf : Window a b f) {c d : ℝ} (hg : Window c d g) (t : ℝ) :
    hat (conv f g) t = hat f t * hat g t := by
  rw [hat_as_fourier,hat_as_fourier,hat_as_fourier]
  refine Eq.trans ?_ (Real.fourier_mul_convolution_eq (R := ℂ)
    hf.integrable.ofReal hg.integrable.ofReal _)
  have h (x : ℝ) : (conv f g x : ℂ) = ∫ t : ℝ, (f t : ℂ) * (g (x-t) : ℂ) := by
    simp only [conv,← Complex.ofReal_mul,integral_complex_ofReal]
  simp_rw [h]
  rfl

end HeineShephard.Spectral
