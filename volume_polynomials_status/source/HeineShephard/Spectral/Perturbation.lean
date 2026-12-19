module

public import HeineShephard.Spectral.Young
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! An even mean-zero perturbation has a transform of order two
at the origin, uniformly in the perturbation's L² norm. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real

namespace HeineShephard.Spectral

def cosine (f : ℝ → ℝ) (t : ℝ) := ∫ x : ℝ, Real.cos (t*x) * f x
def weight (t : ℝ) := min (t^2) 1

theorem weight_nonneg (t : ℝ) : 0 ≤ weight t := le_min (sq_nonneg _) zero_le_one

theorem weight_le_sq (t : ℝ) : weight t ≤ t^2 := min_le_left _ _

theorem weight_le_one (t : ℝ) : weight t ≤ 1 := min_le_right _ _

variable {a b : ℝ} {f : ℝ → ℝ}

theorem Window.cosine_integrable (hf : Window a b f) (t : ℝ) :
    Integrable (fun x => Real.cos (t*x) * f x) := by
  apply hf.integrable.norm.mono'
  · exact (by fun_prop : Continuous (fun x : ℝ => Real.cos (t*x))).aestronglyMeasurable.mul
      hf.mem.aestronglyMeasurable
  · refine Eventually.of_forall (fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)

theorem Window.cosine_eq (hf : Window a b f) (t : ℝ) : cosine f t = (hat f t).re := by
  let v := fun x : ℝ => Complex.exp (Complex.I * (t:ℂ) * x) * (f x:ℂ)
  have hi : Integrable v := by
    apply hf.integrable.norm.mono'
    · exact (by fun_prop : Continuous (fun x : ℝ => Complex.exp (Complex.I * (t:ℂ) * x))).aestronglyMeasurable.mul
        (hf.mem.ofReal (K := ℂ)).aestronglyMeasurable
    · refine Eventually.of_forall (fun x => ?_)
      simp only [v,norm_mul,phase_norm,one_mul,Complex.norm_real,le_refl]
  refine Eq.trans ?_ (integral_re hi)
  apply integral_congr_ae
  refine Eventually.of_forall (fun x => ?_)
  change cos (t*x) * f x = (v x).re
  rw [show v x = Complex.exp (((t*x:ℝ):ℂ) * Complex.I) * (f x:ℂ) by
    unfold v; push_cast; ring_nf, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.exp_ofReal_mul_I_re]

theorem symbol_cosine (h : H) (t : ℝ) :
    symbol h t = cosine (profile h) t ^ 2 := by
  have he := Complex.conj_eq_iff_re.mp (hat_even_real (profile_even h) t)
  rw [symbol_sq, (profile_window h).cosine_eq]
  conv_lhs => rw [← he]
  simp

theorem cosine_profile (h : H) (t : ℝ) :
    cosine (profile h) t = cosine uniform t + cosine h.val t := by
  unfold cosine profile
  simp_rw [mul_add]
  exact integral_add (uniform_window.cosine_integrable t)
    ((perturbation_window h).cosine_integrable t)

theorem cosine_zero (t : ℝ) : cosine (profile 0) t = cosine uniform t := by
  rw [cosine_profile]
  have he : cosine (0 : H).val t = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure ℝ))]
      with x hx
    change Real.cos (t*x) * (0:L2R) x = 0
    rw [hx,Pi.zero_apply,mul_zero]
  rw [he,add_zero]

theorem perturbation_abs (h : H) : (∫ x, |h.val x|) ≤ 2 * ‖h‖ := by
  have hm := (perturbation_window h).abs.mean_bound (by norm_num)
  have hs : sqNorm (fun x => |h.val x|) = sqNorm h.val := by simp [sqNorm]
  rw [hs,sqNorm_L2R] at hm
  change _ ≤ _ * ‖h‖ ^ 2 at hm
  nlinarith [norm_nonneg h]

theorem cosine_perturbation (h : H) (t : ℝ) :
    |cosine h.val t| ≤ 2 * ‖h‖ * weight t := by
  let w := perturbation_window h
  rw [weight,mul_min_of_nonneg _ _ (by positivity),mul_one]
  refine le_min ?_ ?_
  · have hh : (∫ x : ℝ, h.val x) = 0 := by
      rw [← setIntegral_eq_integral_of_ae_compl_eq_zero h.support]
      exact h.mean
    rw [cosine,← sub_zero (∫ x : ℝ, cos (t*x) * h.val x),← hh,
      ← integral_sub (w.cosine_integrable t) w.integrable]
    apply (abs_integral_le_integral_abs).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (perturbation_abs h) (sq_nonneg _))
    rw [← integral_mul_const]
    apply integral_mono_ae ((w.cosine_integrable t).sub w.integrable).abs
      (w.integrable.abs.mul_const _)
    filter_upwards [h.support] with x hx
    dsimp
    by_cases hx' : x ∈ box
    · have hsq : x ^ 2 ≤ 1 := by
        have ha : |x| ≤ 1 := abs_le.mpr hx'
        nlinarith [abs_nonneg x,sq_abs x]
      have hb : |cos (t*x)-1| ≤ t^2 := by
        rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
        nlinarith [one_sub_sq_div_two_le_cos (x := t*x),
          mul_le_mul_of_nonneg_left hsq (sq_nonneg t)]
      rw [← sub_one_mul,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    · simp [hx hx']
  · rw [w.cosine_eq]
    exact (Complex.abs_re_le_norm _).trans ((hat_mod_bound _ _).trans (perturbation_abs h))

theorem cosine_profile_bound (h : H) (hh : ‖h‖ ≤ 1) (t : ℝ) :
    |cosine (profile h) t| ≤ 2 := by
  have hm := (profile_window h).abs.mean_bound (by norm_num)
  have hs : sqNorm (fun x => |profile h x|) = sqNorm (profile h) := by simp [sqNorm]
  rw [hs,profile_sq] at hm
  rw [(profile_window h).cosine_eq]
  refine (Complex.abs_re_le_norm _).trans ((hat_mod_bound _ _).trans ?_)
  nlinarith [norm_nonneg h]

theorem symbol_compare (h : H) (hh : ‖h‖ ≤ 1) (t : ℝ) :
    |symbol h t - symbol 0 t| ≤ 8 * ‖h‖ * weight t := by
  have ha : |cosine (profile h) t + cosine (profile 0) t| ≤ 4 := by
    apply (abs_add_le _ _).trans
    linarith [cosine_profile_bound h hh t,cosine_profile_bound 0 (by simp) t]
  have he : cosine (profile h) t - cosine (profile 0) t = cosine h.val t := by
    rw [cosine_zero,cosine_profile]
    ring
  rw [symbol_cosine,symbol_cosine,sq_sub_sq,abs_mul,he]
  apply (mul_le_mul ha (cosine_perturbation h t) (abs_nonneg _) (by norm_num)).trans
  exact le_of_eq (by ring)

end HeineShephard.Spectral
