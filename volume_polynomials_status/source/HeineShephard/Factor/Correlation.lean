module

public import HeineShephard.Factor.HalfTransform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The one-sided correlation operator

We use a nonsymmetrized bilinear operator. The two estimates in
different orders give the sharp supremum-norm contraction bound on
the diagonal, using only an L¹ constraint on the inputs.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral.Factor

open MeasureTheory Set Filter

theorem lOne_interval (f : Curve) : lOne f = ∫ t in (0 : ℝ)..2, |val f t| := by
  rw [lOne, Seg, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le
    (by norm_num : (0 : ℝ) ≤ 2)]

@[fun_prop] theorem lOne_continuous : Continuous lOne := by
  have he : lOne = (fun f : Curve => ∫ t in (0 : ℝ)..2, |val f t|) := funext lOne_interval
  rw [he]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun p : Curve × ℝ => |p.1 (clamp p.2)|)
  fun_prop

theorem lOne_add (f g : Curve) : lOne (f + g) ≤ lOne f + lOne g := by
  unfold lOne
  rw [← integral_add (integrable_val_on f).abs (integrable_val_on g).abs]
  exact integral_mono (integrable_val_on _).abs
    ((integrable_val_on _).abs.add (integrable_val_on _).abs) fun _ => abs_add_le _ _

theorem lOne_le_norm (f : Curve) : lOne f ≤ 2 * ‖f‖ := by
  have h : lOne f ≤ ∫ _ in Seg, ‖f‖ := by
    exact integral_mono (integrable_val_on f).abs (integrableOn_const measure_Icc_lt_top.ne)
      (val_bound f)
  refine h.trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), sub_zero, smul_eq_mul]

theorem part_le_lOne (f : Curve) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    (∫ t in a..b, |val f t|) ≤ lOne f := by
  rw [lOne_interval]
  exact intervalIntegral.integral_mono_interval ha hab hb
    (Eventually.of_forall fun t => abs_nonneg _) ((continuous_val f).abs.intervalIntegrable _ _)

def corr (f g : Curve) : Curve :=
  ⟨fun x => ∫ t in (0 : ℝ)..(2 - x.val), val f t * val g (t + x.val),
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (by change Continuous (fun p : Seg × ℝ => val f p.2 * val g (p.2 + p.1.val)); fun_prop)
      (by fun_prop)⟩

theorem corr_le_left (f g : Curve) : ‖corr f g‖ ≤ lOne f * ‖g‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (lOne_nonneg f) (norm_nonneg _))).mpr
  intro x
  have hx : 0 ≤ 2 - x.val := sub_nonneg.mpr x.property.2
  have he := part_le_lOne f le_rfl hx (sub_le_self _ x.property.1)
  change ‖∫ t in (0 : ℝ)..(2 - x.val), val f t * val g (t + x.val)‖ ≤ _
  refine (intervalIntegral.norm_integral_le_of_norm_le
    (g := fun t => |val f t| * ‖g‖) hx ?_ (by apply Continuous.intervalIntegrable; fun_prop)).trans ?_
  swap
  · rw [intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
  filter_upwards with t _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (val_bound _ _) (abs_nonneg _)

theorem corr_le_right (f g : Curve) : ‖corr f g‖ ≤ ‖f‖ * lOne g := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (lOne_nonneg g))).mpr
  intro x
  have hx : 0 ≤ 2 - x.val := sub_nonneg.mpr x.property.2
  have he := part_le_lOne g x.property.1 x.property.2 le_rfl
  change ‖∫ t in (0 : ℝ)..(2 - x.val), val f t * val g (t + x.val)‖ ≤ _
  refine (intervalIntegral.norm_integral_le_of_norm_le
    (g := fun t => ‖f‖ * |val g (t + x.val)|) hx ?_ (by apply Continuous.intervalIntegrable; fun_prop)).trans ?_
  swap
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun t => |val g t|), zero_add, sub_add_cancel]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
  filter_upwards with t _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (val_bound _ _) (abs_nonneg _)

private theorem icorr (f g : Curve) (x : ℝ) :
    IntervalIntegrable (fun t => val f t * val g (t + x)) volume 0 (2 - x) := by
  apply Continuous.intervalIntegrable
  fun_prop

def T : Curve →L[ℝ] Curve →L[ℝ] Curve :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ corr
      (by
        intro f g h
        ext x
        simp only [corr, val, ContinuousMap.coe_mk, ContinuousMap.add_apply, add_mul]
        exact intervalIntegral.integral_add (icorr f h _) (icorr g h _))
      (by
        intro c f g
        ext x
        simp only [corr, val, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc,
          intervalIntegral.integral_const_mul])
      (by
        intro f g h
        ext x
        simp only [corr, val, ContinuousMap.coe_mk, ContinuousMap.add_apply, mul_add]
        exact intervalIntegral.integral_add (icorr f g _) (icorr f h _))
      (by
        intro c f g
        ext x
        simp only [corr, val, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          mul_left_comm _ c, intervalIntegral.integral_const_mul]))
    2 (by
      intro f g
      exact (corr_le_left f g).trans (mul_le_mul_of_nonneg_right (lOne_le_norm f) (norm_nonneg _)))

theorem T_apply (f g : Curve) (x : Seg) :
    T f g x = ∫ t in (0 : ℝ)..(2 - x.val), val f t * val g (t + x.val) := rfl

theorem T_bound_left (f g : Curve) : ‖T f g‖ ≤ lOne f * ‖g‖ := corr_le_left f g

theorem T_bound_right (f g : Curve) : ‖T f g‖ ≤ ‖f‖ * lOne g := corr_le_right f g

end HeineShephard.Spectral.Factor
