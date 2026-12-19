module

public import HeineShephard.Factor.Correlation
public import HeineShephard.Factor.Symbol

/-!
# Product formula for one-sided autocorrelation

Extend a function by zero on the real line and convolve it with its
reflection. Restriction of the even result to the positive half is
exactly the diagonal of T. The transform product at zero also gives
the L¹ estimate with the factor 1/2.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral.Factor

open MeasureTheory Set Filter

def pad (f : Curve) := Seg.indicator (val f)

theorem pad_integrable (f : Curve) : Integrable (pad f) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrable_val_on f)

theorem pad_support (f : Curve) (x : ℝ) (h : x ∉ Seg) : pad f x = 0 := indicator_of_notMem h _

theorem pad_transform (f : Curve) (w : ℂ) : hat (pad f) w = half f w := by
  have h : modulate w (pad f) = Seg.indicator (fun t => phase w t * (val f t : ℂ)) := by
    funext x
    by_cases hx : x ∈ Seg <;> simp [modulate, pad, hx]
  change (∫ t, modulate w (pad f) t) = _
  rw [h, integral_indicator measurableSet_Icc, half_eq]

def autocorrelation (f : Curve) := conv (fun x => pad f (-x)) (pad f)

theorem autocorrelation_integrable (f : Curve) : Integrable (autocorrelation f) :=
  Integrable.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ)
    (pad_integrable f).comp_neg (pad_integrable f)

theorem autocorrelation_apply (f : Curve) (x : ℝ) :
    autocorrelation f x = ∫ t : ℝ, pad f t * pad f (t + x) := by
  unfold autocorrelation conv
  rw [← integral_neg_eq_self (fun t => pad f (-t) * pad f (x-t))]
  simp only [neg_neg, sub_neg_eq_add, add_comm x]

theorem autocorrelation_even (f : Curve) (x : ℝ) :
    autocorrelation f (-x) = autocorrelation f x := by
  rw [autocorrelation_apply, autocorrelation_apply,
    ← integral_add_right_eq_self (fun t => pad f t * pad f (t + -x)) x]
  simp only [add_neg_cancel_right, mul_comm (pad f _) (pad f _)]

theorem autocorrelation_support (f : Curve) (x : ℝ) (hx : x ∉ Icc (-2 : ℝ) 2) :
    autocorrelation f x = 0 := by
  rw [autocorrelation_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  change pad f t * pad f (t + x) = 0
  by_cases ht : t ∈ Seg
  · have hs : t + x ∉ Seg := by
      intro he
      apply hx
      constructor <;> linarith [he.1, he.2, ht.1, ht.2]
    rw [pad_support f _ hs, mul_zero]
  rw [pad_support f _ ht, zero_mul]

theorem autocorrelation_pos (f : Curve) {x : ℝ} (hx : x ∈ Seg) :
    val (T f f) x = autocorrelation f x := by
  have h : (fun t => pad f t * pad f (t + x)) =
      (Icc (0 : ℝ) (2-x)).indicator (fun t => val f t * val f (t+x)) := by
    funext t
    have hc : t ∈ Icc 0 (2-x) ↔ t ∈ Seg ∧ t+x ∈ Seg := by
      simp only [Seg, mem_Icc]
      constructor
      · rintro ⟨h₁,h₂⟩
        refine ⟨⟨h₁, ?_⟩, ?_, ?_⟩ <;> linarith [hx.1]
      · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
        exact ⟨h₁, by linarith⟩
    by_cases ht : t ∈ Seg <;> by_cases hs : t + x ∈ Seg <;> simp [pad, indicator, hc, ht, hs]
  rw [autocorrelation_apply, h, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, val, clamp_of_mem hx, T_apply,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2)]

theorem paired_T (f : Curve) (w : ℂ) : paired (T f f) w = half f w * half f (-w) := by
  have h1 := integrable_modulate (pad_integrable f) (Eventually.of_forall (pad_support f)) w
  have h2 : Integrable (modulate w (fun x => pad f (-x))) := by
    apply integrable_modulate (pad_integrable f).comp_neg (a := -2) (b := 0)
    filter_upwards with x hx
    apply pad_support
    intro h
    exact hx ⟨by linarith [h.2], by linarith [h.1]⟩
  rw [← hat_eq_paired _ (autocorrelation_integrable f) (autocorrelation_support f)
    (autocorrelation_even f) (fun _ => autocorrelation_pos f), autocorrelation,
    hat_conv w h2 h1, hat_neg_reflect, pad_transform, pad_transform, mul_comm]

def absolute (f : Curve) : Curve := ⟨fun x => |f x|, f.continuous.abs⟩

theorem T_absolute (f : Curve) (x : Seg) : |T f f x| ≤ T (absolute f) (absolute f) x := by
  rw [T_apply, T_apply, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm (sub_nonneg.mpr x.property.2)).trans_eq ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [Real.norm_eq_abs, abs_mul]
  rfl

theorem mass_T (f : Curve) :
    (∫ t in Seg, val (T f f) t) = (∫ t in Seg, val f t)^2 / 2 := by
  have e := paired_T f 0
  simp only [paired, neg_zero, half_zero] at e
  have h : (∫ t in Seg, val (T f f) t) + (∫ t in Seg, val (T f f) t) =
      (∫ t in Seg, val f t) * (∫ t in Seg, val f t) := by exact_mod_cast e
  linarith

theorem lOne_T (f : Curve) : lOne (T f f) ≤ lOne f ^ 2 / 2 := by
  refine le_trans ?_ (mass_T (absolute f)).le
  exact integral_mono (integrable_val_on _).abs (integrable_val_on _)
    (fun t => T_absolute f (clamp t))

end HeineShephard.Spectral.Factor
