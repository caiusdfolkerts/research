module

public import HeineShephard.Factor.HalfTransform
public import HeineShephard.Analysis.Symbol

/-! # Transform identities for every admissible short profile -/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace Factor

theorem hat_eq_paired {f : ℝ → ℝ} (g : Curve) (hi : Integrable f)
    (hs : ∀ x, x ∉ Icc (-2 : ℝ) 2 → f x = 0) (he : ∀ x, f (-x) = f x)
    (hg : ∀ x ∈ Seg, val g x = f x) (w : ℂ) : hat f w = paired g w := by
  have hm := integrable_modulate hi (Eventually.of_forall hs) w
  have hn : ∀ x, x ∉ Icc (-2 : ℝ) 2 → modulate w f x = 0 :=
    fun x h => by simp [modulate, hs x h]
  have hm₁ : IntervalIntegrable (modulate w f) volume (-2) 0 := hm.intervalIntegrable
  have hm₂ : IntervalIntegrable (modulate w f) volume 0 2 := hm.intervalIntegrable
  have hneg := intervalIntegral.integral_comp_neg (modulate w f) (a := 0) (b := 2)
  rw [neg_zero] at hneg
  change (∫ x, modulate w f x) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
    ← intervalIntegral.integral_add_adjacent_intervals hm₁ hm₂, ← hneg, add_comm, paired,
    half_interval, half_interval]
  congr 1
  · refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
    rw [hg x hx]
    rfl
  · refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
    simp only [modulate, he, phase_neg, hg x hx]

theorem kernel_hat (h : H) (w : ℂ) : hat (kernel h) w = paired (K h) w :=
  hat_eq_paired _ (kernel_integrable h) (kernel_support h) (kernel_even h)
    (fun _ => val_K h) w

theorem kernel_hat_even (h : H) (w : ℂ) : hat (kernel h) (-w) = hat (kernel h) w := by
  rw [kernel_hat, kernel_hat, paired, paired, neg_neg, add_comm]

theorem kernel_hat_real (h : H) (t : ℝ) : hat (kernel h) t = (symbol h t : ℂ) := by
  have hc := hat_conj (kernel h) t
  rw [Complex.conj_ofReal, kernel_hat_even] at hc
  have hi := congrArg Complex.im hc
  rw [Complex.conj_im] at hi
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    linarith

theorem kernel_hat_analytic (h : H) (w : ℂ) :
    AnalyticAt ℝ (fun x : H × ℂ => hat (kernel x.1) x.2) (h, w) := by
  simp only [kernel_hat, paired]
  have hk : AnalyticAt ℝ (fun x : H × ℂ => K x.1) (h, w) :=
    (analytic_K h).comp_of_eq (analyticAt_fst (p := (h, w))) rfl
  exact ((half_analytic (K h) w).comp_of_eq (hk.prod analyticAt_snd) rfl).add
    ((half_analytic (K h) (-w)).comp_of_eq (hk.prod analyticAt_snd.neg) rfl)

theorem kernel_hat_entire (h : H) : Differentiable ℂ (hat (kernel h)) := by
  have he : hat (kernel h) = fun w => half (K h) w + half (K h) (-w) :=
    funext (kernel_hat h)
  rw [he]
  exact fun w => ((half_entire (K h) w).add
    ((half_entire (K h) (-w)).comp_of_eq (analyticAt_id (z := w)).neg rfl)).differentiableAt

end Factor

theorem symbol_laws : SymbolLaws where
  analytic := Factor.kernel_hat_analytic 0
  entire := Factor.kernel_hat_entire
  real := Factor.kernel_hat_real
  even := Factor.kernel_hat_even
  mean := by
    intro h
    simp [symbol, Factor.hat_zero, integral_kernel]
  cont := kernel_cont
  symm := kernel_even
  supp := kernel_support
  unif := Factor.kernel_unif
  triangle := kernel_triangle

theorem base_transform : BaseTransform := hat_kernel_zero

end HeineShephard.Spectral
