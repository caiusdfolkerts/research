module

public import HeineShephard.Spectral.TwoPeriods
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The Dirichlet sine on the translated interval and its exact
Fourier moment. Its endpoint values vanish, eliminating all boundary
terms in integration by parts. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter

namespace HeineShephard.Spectral

def truncate (a b : ℝ) (f : ℝ → ℝ) := (Icc a b).indicator f

theorem truncate_window {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    Window a b (truncate a b f) := by
  refine ⟨?_,Eventually.of_forall (fun _ h => Set.indicator_of_notMem h _)⟩
  apply (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := by
    exact ⟨by simp⟩
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    (s := Icc a b)
  exact MemLp.of_bound hf.aestronglyMeasurable C (ae_restrict_mem measurableSet_Icc |>.mono hC)

theorem sqNorm_truncate (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    sqNorm (truncate a b f) = ∫ x in a..b, f x ^ 2 := by
  have he (x : ℝ) : (truncate a b f x)^2 = (Icc a b).indicator (fun y => f y ^ 2) x := by
    by_cases hx : x ∈ Icc a b <;> simp [truncate,hx]
  simp only [sqNorm,he]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hab]

theorem hat_truncate (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    hat (truncate a b f) t =
      ∫ x in a..b, Complex.exp (Complex.I * (t : ℂ) * x) * f x := by
  have he (x : ℝ) : Complex.exp (Complex.I * (t : ℂ) * x) * truncate a b f x =
      (Icc a b).indicator (fun y => Complex.exp (Complex.I * (t : ℂ) * y) * f y) x := by
    by_cases hx : x ∈ Icc a b <;> simp [truncate,hx]
  simp only [hat,he]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hab]

def test (L : ℝ) := truncate 0 L (fun x => sin (π/L*x))
def test' (L : ℝ) := truncate 0 L (fun x => cos (π/L*x) * (π/L))

theorem test_window (L : ℝ) : Window 0 L (test L) :=
  truncate_window (by fun_prop) _ _

theorem test'_window (L : ℝ) : Window 0 L (test' L) :=
  truncate_window (by fun_prop) _ _

variable {L : ℝ}

theorem norm_test (hp : 0 < L) : sqNorm (test L) = L/2 := by
  have hc := (div_pos pi_pos hp).ne'
  rw [test,sqNorm_truncate _ hp.le,intervalIntegral.integral_comp_mul_left
    (fun x => sin x ^ 2) hc,mul_zero,div_mul_cancel₀ _ hp.ne',integral_sin_sq]
  simp only [sin_zero,sin_pi,zero_mul,sub_zero,zero_add,smul_eq_mul]
  field_simp

theorem norm_test' (hp : 0 < L) :
    sqNorm (test' L) = sqNorm (test L) * (π/L)^2 := by
  have hc := (div_pos pi_pos hp).ne'
  rw [norm_test hp,test',sqNorm_truncate _ hp.le]
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_mul_left
    (fun x => cos x ^ 2) hc,mul_zero,div_mul_cancel₀ _ hp.ne',integral_cos_sq]
  simp only [sin_zero,sin_pi,mul_zero,sub_zero,zero_add,smul_eq_mul]
  field_simp

theorem hat_test_derivative (hp : 0 < L) (t : ℝ) :
    hat (test' L) t = -(Complex.I * t) * hat (test L) t := by
  let u := fun x : ℝ => Complex.exp (Complex.I * (t:ℂ) * x)
  let u' := fun x : ℝ => Complex.I * (t:ℂ) * u x
  let v := fun x : ℝ => ((sin (π/L*x)):ℂ)
  let v' := fun x : ℝ => ((cos (π/L*x) * (π/L) : ℝ):ℂ)
  have hu (x : ℝ) : HasDerivAt u (u' x) x := by
    simpa [u,u',mul_comm] using
      (((hasDerivAt_id' x).ofReal_comp.const_mul (Complex.I * (t:ℂ))).cexp)
  have hv (x : ℝ) : HasDerivAt v (v' x) x := by
    simpa [v,v'] using (((hasDerivAt_id' x).const_mul (π/L)).sin.ofReal_comp)
  have hiu : Continuous u' := by unfold u' u;fun_prop
  have hiv : Continuous v' := by unfold v';fun_prop
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hu x)
    (fun x _ => hv x) (hiu.intervalIntegrable 0 L) (hiv.intervalIntegrable 0 L)
  rw [test',test,hat_truncate _ hp.le,hat_truncate _ hp.le]
  change (∫ x in (0:ℝ)..L, u x * v' x) =
    -(Complex.I * t) * (∫ x in (0:ℝ)..L, u x * v x)
  have hv0 : v 0 = 0 := by simp [v]
  have hvL : v L = 0 := by simp only [v,div_mul_cancel₀ π hp.ne',sin_pi,Complex.ofReal_zero]
  rw [hh,hv0,hvL,mul_zero,mul_zero,sub_zero,zero_sub,neg_mul,← intervalIntegral.integral_const_mul]
  simp only [u',mul_assoc]

theorem hat_test_norm (hp : 0 < L) (t : ℝ) :
    ‖hat (test' L) t‖^2 = ‖hat (test L) t‖^2 * t^2 := by
  rw [hat_test_derivative hp,norm_mul,norm_neg,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,one_mul,mul_pow,sq_abs,mul_comm]

end HeineShephard.Spectral
