module

public import HeineShephard.Operator.Branch
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Differentiating the principal eigenpair along an arbitrary short profile -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral.Variation

variable {L : ℝ} {h : H} {F : H → Signal L}

theorem derivative_relation (ha : AnalyticAt ℝ F h)
    (hp : AnalyticAt ℝ (peak L) h) (he : ∀ᶠ k in 𝓝 h, Principal k (F k)) (d : H)
    (y : Signal L) :
    fderiv ℝ (peak L) h d * ⟪F h,y⟫ + J L h (fderiv ℝ F h d) y =
      2 * ⟪mixedOperator L h d (F h),y⟫ := by
  have hc := hasDerivAt_const (0:ℝ) y
  have hv := (synthesis_line h d (along ha d)).inner ℝ (synthesis_line h d hc)
  have hw := (along hp d).mul ((along ha d).inner ℝ hc)
  have heq :
      (fun t : ℝ => ⟪synthesis L (h + t • d) (F (h + t • d)),synthesis L (h + t • d) y⟫) =ᶠ[𝓝 0]
        ((fun t : ℝ => peak L (h+t • d)) * (fun t : ℝ => ⟪F (h+t • d),y⟫)) := by
    filter_upwards [(line_limit h d).eventually he] with t ht using ht.Q y
  have hi := hv.unique (hw.congr_of_eventuallyEq heq)
  simp only [zero_smul,add_zero,map_zero,inner_zero_right,zero_add] at hi
  rw [inner_add_left,mixed_flip,← mixed_apply,← Q_eq] at hi
  rw [J_peak]
  linarith

theorem eigenvalue_deriv (ha : AnalyticAt ℝ F h)
    (hp : AnalyticAt ℝ (peak L) h) (he : ∀ᶠ k in 𝓝 h, Principal k (F k)) (d : H) :
    fderiv ℝ (peak L) h d * ‖F h‖^2 = 2 * ⟪mixedOperator L h d (F h),F h⟫ := by
  have hi := derivative_relation ha hp he d (F h)
  rwa [J_symm,he.self_of_nhds.eigen,add_zero,real_inner_self_eq_norm_sq] at hi

theorem vector_deriv (hL : long L) (hh : small h) (ha : AnalyticAt ℝ F h)
    (hp : AnalyticAt ℝ (peak L) h) (he : ∀ᶠ k in 𝓝 h, Principal k (F k)) (d : H) :
    offPrincipal (F h) (fderiv ℝ F h d) = (2:ℝ) • reduced (F h) hL hh (mixedOperator L h d (F h)) := by
  have hf := he.self_of_nhds
  have hn : ‖F h‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hf.nonzero)
  rw [← map_smul]
  apply hf.reduced_unique hL hh (hf.off_inner _)
  intro y
  rw [hf.off_J,offPrincipal_apply,inner_sub_left,real_inner_smul_left (F h) y _,
    real_inner_smul_left _ y (2:ℝ),real_inner_smul_right (F h) _ (2:ℝ)]
  have hq : 2 * ⟪F h,mixedOperator L h d (F h)⟫ / ‖F h‖^2 = fderiv ℝ (peak L) h d := by
    rw [real_inner_comm,← eigenvalue_deriv ha hp he d,mul_div_cancel_right₀ _ hn]
  rw [hq]
  linarith [derivative_relation ha hp he d y]

end HeineShephard.Spectral.Variation
