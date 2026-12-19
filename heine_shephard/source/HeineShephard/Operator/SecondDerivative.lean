module

public import HeineShephard.Operator.FirstDerivative

/-!
# The second variation of the principal eigenvalue

Differentiating the scalar first variation along a local analytic principal
family leaves just the projected derivative of the vector. On the orthogonal
complement the first differential equation identifies this vector with
twice the reduced resolvent applied to the mixed operator.
-/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral.Variation

variable {L : ℝ} {h : H} {F : H → Signal L}

theorem second_relation (ha : AnalyticAt ℝ F h)
    (hp : AnalyticAt ℝ (peak L) h) (he : ∀ᶠ k in 𝓝 h, Principal k (F k)) (d : H) :
    fderiv ℝ (fderiv ℝ (peak L)) h d d * ‖F h‖^2 +
        2 * fderiv ℝ (peak L) h d * ⟪F h,fderiv ℝ F h d⟫ =
      2 * ‖changeMap L d (F h)‖^2 + 4 * ⟪mixedOperator L h d (F h),fderiv ℝ F h d⟫ := by
  have hm : ∀ᶠ k in 𝓝 h,
      fderiv ℝ (peak L) k d * ⟪F k,F k⟫ = 2 * ⟪synthesis L k (F k),changeMap L d (F k)⟫ := by
    filter_upwards [ha.eventually_analyticAt,hp.eventually_analyticAt,
      eventually_eventually_nhds.mpr he] with k hk hq hr
    rw [real_inner_self_eq_norm_sq,eigenvalue_deriv hk hq hr d,mixed_apply]
  have dh := along ha d
  have h₁ := (CurvatureEstimate.first_deriv hp d).mul (dh.inner ℝ dh)
  have h₂ := ((synthesis_line h d dh).inner ℝ (change_line d dh)).const_mul 2
  have hl := h₁.unique (h₂.congr_of_eventuallyEq ((line_limit h d).eventually hm))
  simp only [zero_smul,add_zero,inner_add_left,real_inner_self_eq_norm_sq] at hl
  rw [← mixed_apply,← mixed_apply,mixed_symmetry h d (fderiv ℝ F h d) (F h),
    real_inner_comm (F h) (fderiv ℝ F h d)] at hl
  linarith

theorem projected_term (ha : AnalyticAt ℝ F h)
    (hp : AnalyticAt ℝ (peak L) h) (he : ∀ᶠ k in 𝓝 h, Principal k (F k)) (d : H)
    (v : Signal L) :
    4 * ⟪mixedOperator L h d (F h),offPrincipal (F h) v⟫ =
    4 * ⟪mixedOperator L h d (F h),v⟫ - 2 * fderiv ℝ (peak L) h d * ⟪F h,v⟫ := by
  have hn := norm_pos_iff.mpr he.self_of_nhds.nonzero
  have hq := eigenvalue_deriv ha hp he d
  rw [offPrincipal_apply,inner_sub_right,real_inner_smul_right _ (F h) _]
  rw [show ⟪mixedOperator L h d (F h),F h⟫ =
    fderiv ℝ (peak L) h d * ‖F h‖^2 / 2 by linarith]
  field_simp
  ring

theorem eigenvalue_second (hL : long L) (hh : small h) (ha : AnalyticAt ℝ F h)
    (hp : AnalyticAt ℝ (peak L) h) (he : ∀ᶠ k in 𝓝 h, Principal k (F k)) (d : H) :
    fderiv ℝ (fderiv ℝ (peak L)) h d d * ‖F h‖^2 =
      2 * ‖changeMap L d (F h)‖^2 +
        8 * ⟪mixedOperator L h d (F h),reduced (F h) hL hh (mixedOperator L h d (F h))⟫ := by
  have hv := projected_term ha hp he d (fderiv ℝ F h d)
  rw [vector_deriv hL hh ha hp he d,real_inner_smul_right (mixedOperator L h d (F h)) _ (2:ℝ)] at hv
  linarith [second_relation ha hp he d]

end HeineShephard.Spectral.Variation
