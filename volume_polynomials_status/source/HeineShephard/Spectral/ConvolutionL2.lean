module

public import HeineShephard.Spectral.Parseval

/-! Pointwise convolution, support and the finite-period form of
Young's inequality, proved for the representatives used in (5.1). -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace HeineShephard.Spectral

variable {a b c d : ℝ} {f g u v : ℝ → ℝ}

theorem ae_reflect {P : ℝ → Prop} (h : ∀ᵐ x : ℝ, P x) (a : ℝ) :
    ∀ᵐ x : ℝ, P (a-x) :=
  (volume.measurePreserving_sub_left a).quasiMeasurePreserving.ae h

theorem ae_translate {P : ℝ → Prop} (h : ∀ᵐ x : ℝ, P x) (a : ℝ) :
    ∀ᵐ x : ℝ, P (x+a) :=
  (measurePreserving_add_right volume a).quasiMeasurePreserving.ae h

theorem ae_negate {P : ℝ → Prop} (h : ∀ᵐ x : ℝ, P x) : ∀ᵐ x : ℝ, P (-x) :=
  (volume.measurePreserving_neg).quasiMeasurePreserving.ae h

theorem conv_congr (hf : f =ᵐ[volume] u) (hg : g =ᵐ[volume] v) :
    conv f g = conv u v := by
  funext x
  exact integral_congr_ae (hf.mul (ae_reflect hg x))

theorem conv_comm (f g : ℝ → ℝ) : conv f g = conv g f := by
  funext x
  unfold conv
  rw [← integral_sub_left_eq_self (fun t => f t * g (x-t)) volume x]
  simp [mul_comm]

theorem conv_integrable (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (x : ℝ) :
    Integrable (fun t => f t * g (x-t)) :=
  hf.integrable_mul (hg.comp_measurePreserving (volume.measurePreserving_sub_left x))

theorem conv_product (f g : ℝ → ℝ) (x : ℝ) :
    conv f g x = product f (fun t => g (x-t)) := rfl

theorem conv_sq_bound (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (x : ℝ) :
    (conv f g x)^2 ≤ sqNorm f * sqNorm g := by
  have hg' : MemLp (fun t => g (x-t)) 2 volume :=
    hg.comp_measurePreserving (volume.measurePreserving_sub_left x)
  have he : sqNorm (fun t => g (x-t)) = sqNorm g :=
    integral_sub_left_eq_self (fun t => (g t)^2) volume x
  rw [conv_product]
  exact (product_bound hf hg').trans_eq (by rw [he])

theorem conv_abs_le (f g : ℝ → ℝ) (x : ℝ) :
    |conv f g x| ≤ conv (fun t => |f t|) (fun t => |g t|) x := by
  simpa only [conv,Real.norm_eq_abs,abs_mul] using
    norm_integral_le_integral_norm (μ := volume) (fun t => f t * g (x-t))

theorem Window.conv_out (hf : Window a b f) (hg : Window c d g)
    {x : ℝ} (hx : x ∉ Icc (a+c) (b+d)) : conv f g x = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hf.supp,ae_reflect hg.supp x] with t ht ht'
  by_cases h : t ∈ Icc a b
  · have hh : x-t ∉ Icc c d := by
      simp only [mem_Icc] at h hx ⊢
      grind
    simp [ht' hh]
  · simp [ht h]

theorem Window.convolve (hf : Window a b f) (hg : Window c d g) :
    Window (a+c) (b+d) (conv f g) := by
  refine ⟨?_,Eventually.of_forall (fun _ => hf.conv_out hg)⟩
  have hi : Integrable (conv f g) :=
    hf.integrable.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg.integrable
  let C := Real.sqrt (sqNorm f * sqNorm g)
  have hm : MemLp ((Icc (a+c) (b+d)).indicator (fun _ => C)) 2 volume :=
    memLp_indicator_const _ measurableSet_Icc.nullMeasurableSet _ (.inr measure_Icc_lt_top.ne)
  apply hm.of_le hi.aestronglyMeasurable
  refine Eventually.of_forall (fun x => ?_)
  by_cases hx : x ∈ Icc (a+c) (b+d)
  · have h := Real.sqrt_le_sqrt (conv_sq_bound hf.mem hg.mem x)
    rw [Real.sqrt_sq_eq_abs] at h
    simpa [C,hx,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using h
  · simp [hx,hf.conv_out hg hx]

theorem Window.conv_parseval (hf : Window a b f) (hg : Window c d g) {T : ℝ}
    (hT : 0 < T) (hs : b-a+(d-c) ≤ T) :
    HasSum (fun j => ‖hat f (freq T j)‖ ^ 2 * ‖hat g (freq T j)‖ ^ 2)
      (T * sqNorm (conv f g)) := by
  have hh := (hf.convolve hg).parseval hT (by linarith)
  simpa only [hf.hat_convolution hg,norm_mul,mul_pow] using hh

end HeineShephard.Spectral
