module

public import HeineShephard.Factor.HalfTransform
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.LinearCombination

/-!
# Terminal integration and the transformed second derivative

The continuous function on [0,2] is extended by constants at the two
endpoints before integration. This gives ordinary two-sided derivatives
at the endpoints as well. Pairing the transforms at w and −w cancels
the odd boundary term.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral.Factor

open MeasureTheory Set

def back (f : Curve) (x : ℝ) := ∫ t in x..2, val f t

theorem back_deriv (f : Curve) (x : ℝ) : HasDerivAt (back f) (-val f x) x :=
  intervalIntegral.integral_hasDerivAt_left ((continuous_val f).intervalIntegrable _ _)
    (continuous_val f).aestronglyMeasurable.stronglyMeasurableAtFilter (continuous_val f).continuousAt

@[fun_prop] theorem continuous_back (f : Curve) : Continuous (back f) :=
  continuous_iff_continuousAt.mpr fun x => (back_deriv f x).continuousAt

@[simp] theorem back_two (f : Curve) : back f 2 = 0 := by simp [back]

def J : Curve →L[ℝ] Curve :=
  LinearMap.mkContinuous
    { toFun := fun f : Curve => ⟨fun x => back f x.val, (continuous_back f).comp continuous_subtype_val⟩
      map_add' := by
        intro f g
        ext x
        exact intervalIntegral.integral_add ((continuous_val f).intervalIntegrable _ _)
          ((continuous_val g).intervalIntegrable _ _)
      map_smul' := by
        intro c f
        ext x
        exact intervalIntegral.integral_smul c (val f) }
    2 (by
      intro f
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro x
      change ‖∫ t in x.val..2, val f t‖ ≤ _
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (fun t _ => f.norm_coe_le_norm (clamp t))).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr x.property.2), mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ x.property.1) (norm_nonneg _))

theorem J_apply (f : Curve) (x : Seg) : J f x = back f x.val := rfl

theorem val_J (f : Curve) {x : ℝ} (hx : x ∈ Seg) : val (J f) x = back f x := by
  rw [val, clamp_of_mem hx, J_apply]

def D : Curve →L[ℝ] Curve := J.comp J

theorem D_apply (f : Curve) : D f = J (J f) := rfl

theorem phase_deriv (w : ℂ) (x : ℝ) :
    HasDerivAt (phase w) (Complex.I * w * phase w x) x := by
  have h : HasDerivAt (fun t : ℝ => Complex.I * w * (t : ℂ)) (Complex.I * w) x := by
    simpa using ((hasDerivAt_id (x : ℂ)).const_mul (Complex.I * w)).comp_ofReal
  rw [mul_comm]
  exact h.cexp

theorem half_J (f : Curve) (w : ℂ) :
    Complex.I * w * half (J f) w = half f w - back f 0 := by
  have he : half (J f) w = ∫ t : ℝ in 0..2, phase w t * (back f t : ℂ) := by
    rw [half_interval]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at ht
    rw [val_J f ht]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := 2) (u := phase w) (u' := fun x => Complex.I * w * phase w x)
    (v := fun x => (back f x : ℂ)) (v' := fun x => -(val f x : ℂ))
    (fun x _ => phase_deriv w x)
    (fun x _ => by simpa only [Complex.ofReal_neg] using (back_deriv f x).ofReal_comp)
    ((show Continuous (fun x => Complex.I * w * phase w x) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x => -(val f x : ℂ)) by fun_prop).intervalIntegrable _ _)
  simp only [mul_neg, intervalIntegral.integral_neg, back_two, Complex.ofReal_zero,
    mul_zero, phase_at_zero, one_mul, mul_assoc (Complex.I * w), intervalIntegral.integral_const_mul,
    ← he, ← half_interval] at h
  linear_combination h

theorem paired_D (f : Curve) (w : ℂ) :
    w ^ 2 * paired (D f) w = 2 * (back f 0 : ℂ) - paired f w := by
  have sec (z : ℂ) : (Complex.I * z) ^ 2 * half (D f) z =
      half f z - back f 0 - Complex.I * z * (back (J f) 0 : ℂ) := by
    rw [D_apply, sq, mul_assoc, half_J, mul_sub, half_J]
  have e := congrArg₂ (· + ·) (sec w) (sec (-w))
  simp only [mul_neg, neg_sq, mul_pow, Complex.I_sq] at e
  unfold paired
  linear_combination -e

end HeineShephard.Spectral.Factor
