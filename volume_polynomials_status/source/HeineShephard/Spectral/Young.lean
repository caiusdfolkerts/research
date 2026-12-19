module

public import HeineShephard.Spectral.ConvolutionL2

/-! Fourier representation of the quadratic form and Young's
inequality on compact intervals. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate

namespace HeineShephard.Spectral

variable {a b c d : ℝ} {f g : ℝ → ℝ}

theorem hat_freq_zero (f : ℝ → ℝ) : hat f 0 = (∫ x : ℝ, f x) := by
  simp only [hat,mul_zero,zero_mul,Complex.exp_zero,one_mul,integral_complex_ofReal]

theorem phase_norm (x t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * x)‖ = 1 := by
  rw [mul_assoc,← Complex.ofReal_mul,Complex.norm_exp_I_mul_ofReal]

theorem hat_mod_bound (g : ℝ → ℝ) (t : ℝ) :
    ‖hat g t‖ ≤ ∫ x : ℝ, |g x| := by
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,le_refl]

theorem Window.young (hf : Window a b f) (hg : Window c d g) :
    sqNorm (conv f g) ≤ sqNorm f * (∫ x, |g x|)^2 := by
  let T := |b-a| + |d-c| + 1
  have hT : 0 < T := by unfold T; positivity
  have h₁ := hf.conv_parseval hg hT (by unfold T; linarith [le_abs_self (b-a), le_abs_self (d-c)])
  have h₂ := (hf.parseval hT (by unfold T; linarith [le_abs_self (b-a),abs_nonneg (d-c)])).mul_right
    ((∫ x, |g x|)^2)
  apply (mul_le_mul_iff_right₀ hT).mp
  rw [← mul_assoc]
  apply hasSum_le _ h₁ h₂
  intro i
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hat_mod_bound g _) 2) (sq_nonneg _)

theorem Window.young_length (hf : Window a b f) (hg : Window c d g) (hcd : c ≤ d) :
    sqNorm (conv f g) ≤ sqNorm f * ((d-c) * sqNorm g) := by
  apply (hf.young hg).trans
  refine mul_le_mul_of_nonneg_left ?_ (sqNorm_nonneg _)
  simpa only [sqNorm,sq_abs] using hg.abs.mean_bound hcd

theorem hat_even_real (hf : ∀ᵐ x : ℝ, f (-x) = f x) (t : ℝ) :
    conj (hat f t) = hat f t := by
  rw [hat,← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  simp [hx,← Complex.exp_conj]

theorem uniform_window : Window (-1) 1 uniform := by
  refine ⟨memLp_indicator_const _ box_measurable.nullMeasurableSet _ (.inr box_finite),?_⟩
  exact Eventually.of_forall (fun _ h => Set.indicator_of_notMem h _)

theorem perturbation_window (h : H) : Window (-1) 1 h.val := ⟨Lp.memLp _,h.support⟩

theorem profile_window (h : H) : Window (-1) 1 (profile h) :=
  uniform_window.add (perturbation_window h)

theorem profile_even (h : H) : ∀ᵐ x : ℝ, profile h (-x) = profile h x := by
  filter_upwards [h.even] with x hx
  have he : -x ∈ box ↔ x ∈ box := by simp only [box,mem_Icc]; constructor <;> rintro ⟨h1,h2⟩ <;>
    constructor <;> linarith
  by_cases hx' : x ∈ box
  · simp [profile,uniform,hx,hx',he.mpr hx']
  · simp [profile,uniform,hx,hx',mt he.mp hx']

theorem symbol_sq (h : H) (t : ℝ) : symbol h t = ‖hat (profile h) t‖^2 := by
  rw [symbol,kernel,(profile_window h).hat_convolution (profile_window h)]
  have he := Complex.mul_conj (hat (profile h) t)
  rw [hat_even_real (profile_even h)] at he
  rw [he,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem profile_mean (h : H) : ∫ x : ℝ, profile h x = Real.sqrt 2 := by
  rw [show profile h = fun x => uniform x + h.val x by rfl,
    integral_add uniform_window.integrable (perturbation_window h).integrable,
    ← setIntegral_eq_integral_of_ae_compl_eq_zero h.support,h.mean,add_zero]
  change (∫ x, box.indicator (fun _ => (Real.sqrt 2)⁻¹) x) = _
  rw [integral_indicator box_measurable,setIntegral_const,box,
    Real.volume_real_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1),smul_eq_mul]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem profile_sq (h : H) : sqNorm (profile h) = 1 + ‖h‖ ^ 2 := by
  have hu : sqNorm uniform = 1 := by
    have he (x : ℝ) : uniform x ^ 2 = box.indicator (fun _ => (1:ℝ)/2) x := by
      by_cases hx : x ∈ box
      · simp [uniform,hx,inv_pow,Real.sq_sqrt,one_div]
      · simp [uniform,hx]
    simp only [sqNorm,he]
    rw [integral_indicator box_measurable,setIntegral_const,box,
      Real.volume_real_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1),smul_eq_mul]
    norm_num
  have hp : product uniform h.val = 0 := by
    have hmul (x : ℝ) : uniform x * h.val x =
        box.indicator (fun y => (Real.sqrt 2)⁻¹ * h.val y) x := by
      by_cases hx : x ∈ box <;> simp [hx,uniform]
    simp only [product,hmul]
    rw [integral_indicator box_measurable,integral_const_mul,h.mean,mul_zero]
  have hi : Integrable (fun x => uniform x * h.val x) :=
    uniform_window.mem.integrable_mul (perturbation_window h).mem
  have he : sqNorm (profile h) = sqNorm uniform + 2*product uniform h.val + sqNorm h.val := by
    have hsum : Integrable (fun x => uniform x ^ 2 + 2 * (uniform x * h.val x)) :=
      uniform_window.mem.integrable_sq.add (hi.const_mul 2)
    unfold sqNorm product
    rw [← integral_const_mul,← integral_add uniform_window.mem.integrable_sq (hi.const_mul _),
      ← integral_add hsum
        (perturbation_window h).mem.integrable_sq]
    congr 1
    funext x
    unfold profile
    ring
  rw [he,hu,hp,sqNorm_L2R]
  simp

end HeineShephard.Spectral
