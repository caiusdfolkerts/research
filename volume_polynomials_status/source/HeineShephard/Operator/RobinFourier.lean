module

public import HeineShephard.Operator.RobinKernel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Fourier multiplier of the comparison operator

With the project's angular frequency convention, the two one-sided
exponential integrals give exactly 1/(1+s²ξ²). Hence the operator before
compression has symbol ξ²/(1+s²ξ²).
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real

namespace HeineShephard.Spectral.Robin

variable {s : ℝ} {f : ℝ → ℝ}

theorem integrable_decay (hs : 0 < s) : Integrable (fun x : ℝ => exp (-|x|/s)) := by
  have h₁ : IntegrableOn (fun x : ℝ => exp (-|x|/s)) (Iic 0) := by
    refine (integrableOn_congr_fun ?_ measurableSet_Iic).mpr
      (integrableOn_exp_mul_Iic (show 0 < 1/s by positivity) 0)
    intro x hx
    dsimp only
    rw [abs_of_nonpos (mem_Iic.mp hx),neg_neg]
    congr 1
    ring
  have h₂ : IntegrableOn (fun x : ℝ => exp (-|x|/s)) (Ioi 0) := by
    refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mpr
      (integrableOn_exp_mul_Ioi (show -(1/s) < 0 by simp [hs]) 0)
    intro x hx
    dsimp only
    rw [abs_of_pos (mem_Ioi.mp hx)]
    congr 1
    ring
  simpa only [Iic_union_Ioi,integrableOn_univ] using h₁.union h₂

theorem integrable_green (hs : 0 < s) : Integrable (green s) :=
  (integrable_decay hs).div_const (2*s)

theorem integrable_phase (hf : Integrable f) (t : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (Complex.I * t * x) * (f x : ℂ)) := by
  refine hf.ofReal.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun x => ?_)
  exact (phase_norm x t).le

theorem hat_green (hs : 0 < s) (t : ℝ) :
    hat (green s) t = ((1+s^2*t^2 : ℝ) : ℂ)⁻¹ := by
  let a := Complex.I * t + 1 / (s : ℂ)
  let b := Complex.I * t - 1 / (s : ℂ)
  have ha : 0 < a.re := by simp [a,← Complex.ofReal_one,← Complex.ofReal_div,hs]
  have hb : b.re < 0 := by simp [b,← Complex.ofReal_one,← Complex.ofReal_div,hs]
  have ha₀ : a ≠ 0 := by intro h; simp [h] at ha
  have hb₀ : b ≠ 0 := by intro h; simp [h] at hb
  have hs₀ : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  let F := fun x : ℝ => Complex.exp (Complex.I * t * x) * (exp (-|x|/s) : ℂ)
  have h₁ : (∫ x in Iic (0:ℝ), F x) = 1/a := by
    have he : EqOn F (fun x : ℝ => Complex.exp (a*x)) (Iic 0) := by
      intro x hx
      dsimp only [F,a]
      rw [abs_of_nonpos (mem_Iic.mp hx),neg_neg,Complex.ofReal_exp,← Complex.exp_add]
      push_cast
      congr 1
      ring
    rw [setIntegral_congr_fun measurableSet_Iic he,integral_exp_mul_complex_Iic ha]
    simp
  have h₂ : (∫ x in Ioi (0:ℝ), F x) = -1/b := by
    have he : EqOn F (fun x : ℝ => Complex.exp (b*x)) (Ioi 0) := by
      intro x hx
      dsimp only [F,b]
      rw [abs_of_pos (mem_Ioi.mp hx),Complex.ofReal_exp,← Complex.exp_add]
      push_cast
      congr 1
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi he,integral_exp_mul_complex_Ioi hb]
    simp
  have he : hat (green s) t = (∫ x, F x)/(2*(s:ℂ)) := by
    rw [← integral_div]
    simp only [hat,green,F,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,
      mul_div_assoc]
  rw [he,← integral_add_compl measurableSet_Iic
    (integrable_phase (integrable_decay hs) t) (s := Iic 0),compl_Iic]
  change ((∫ x in Iic (0:ℝ), F x)+(∫ x in Ioi (0:ℝ), F x))/(2*(s:ℂ)) = _
  have hprod : a*b = -((1+s^2*t^2:ℝ) : ℂ) / (s:ℂ)^2 := by
    dsimp only [a,b]
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq,sub_eq_add_neg]
  have hdiff : b-a = -2/(s:ℂ) := by
    dsimp only [a,b]
    ring
  have hd : ((1+s^2*t^2:ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (1+s^2*t^2:ℝ) ≠ 0 by positivity)
  rw [h₁,h₂,show 1/a + -1/b = (b-a)/(a*b) by field_simp; ring,hdiff,hprod]
  field_simp

theorem integrable_conv (hs : 0 < s) (hf : Integrable f) :
    Integrable (conv f (green s)) :=
  hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (integrable_green hs)

theorem hat_conv (hs : 0 < s) (hf : Integrable f) (t : ℝ) :
    hat (conv f (green s)) t = hat f t * hat (green s) t := by
  rw [hat_as_fourier,hat_as_fourier,hat_as_fourier]
  refine Eq.trans ?_ (Real.fourier_mul_convolution_eq (R := ℂ)
    hf.ofReal (integrable_green hs).ofReal _)
  have h (x : ℝ) : (conv f (green s) x : ℂ) =
      ∫ y : ℝ, (f y : ℂ) * (green s (x-y) : ℂ) := by
    simp only [conv,← Complex.ofReal_mul,integral_complex_ofReal]
  simp_rw [h]
  rfl

theorem hat_multiplier (hs : 0 < s) (hf : Integrable f) (t : ℝ) :
    hat (multiplier s f) t = ((t^2/(1+s^2*t^2) : ℝ) : ℂ) * hat f t := by
  have he : hat (multiplier s f) t =
      (hat f t - hat (conv f (green s)) t)/(s:ℂ)^2 := by
    unfold hat
    rw [← integral_sub (integrable_phase hf t) (integrable_phase (integrable_conv hs hf) t),
      ← integral_div]
    simp only [multiplier,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_sub,
      ← mul_div_assoc,mul_sub]
  rw [he,hat_conv hs hf,hat_green hs]
  have hs₀ : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hd : 1+(s:ℂ)^2*(t:ℂ)^2 ≠ 0 := by
    exact_mod_cast (show (1+s^2*t^2:ℝ) ≠ 0 by positivity)
  push_cast
  field_simp
  ring

end HeineShephard.Spectral.Robin
