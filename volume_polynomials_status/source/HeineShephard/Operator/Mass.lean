module

public import HeineShephard.Operator.Factor

/-!
# Differentiating the mass normalization

The Hessian estimate in the proof of Lemma 5.6 holds on every fixed
multiple of the shrinking radius. These formulas isolate the derivatives
of Ψ from the already controlled derivatives of its numerator.
-/

@[expose] public section
noncomputable section
open Filter
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral.Variation

open CurvatureEstimate

variable {L : ℝ} {h : H}

theorem analytic_objective (hp : AnalyticAt ℝ (peak L) h) :
    AnalyticAt ℝ (objective L) h :=
  hp.div (analyticAt_const.add (Peak.normSq_analytic h)) (mass_pos h).ne'

theorem mass_line (h d : H) :
    HasDerivAt (fun t : ℝ => mass (h+t • d)) (2 * ⟪h,d⟫) 0 := by
  have hd := Peak.line_deriv h d 0
  have hm := (hd.inner ℝ hd).const_add (1:ℝ)
  simpa only [zero_smul,add_zero,real_inner_comm h d,← two_mul,
    real_inner_self_eq_norm_sq,mass] using! hm

theorem twice_inner_line (h d : H) :
    HasDerivAt (fun t : ℝ => 2 * ⟪h+t • d,d⟫) (2 * ‖d‖^2) 0 := by
  have hv := ((Peak.line_deriv h d 0).inner ℝ (hasDerivAt_const (0:ℝ) d)).const_mul 2
  simpa only [inner_zero_right,zero_add,real_inner_self_eq_norm_sq] using! hv

theorem mass_first (hp : AnalyticAt ℝ (peak L) h) (d : H) :
    fderiv ℝ (peak L) h d =
      2 * ⟪h,d⟫ * objective L h + mass h * fderiv ℝ (objective L) h d := by
  have hm := (mass_line h d).mul (along (analytic_objective hp) d)
  have hv : (fun t : ℝ => peak L (h+t • d)) =ᶠ[𝓝 (0:ℝ)]
      ((fun t => mass (h+t • d)) * fun t => objective L (h+t • d)) :=
    Eventually.of_forall fun t => (mass_objective L _).symm
  simpa only [zero_smul,add_zero] using (along hp d).unique (hm.congr_of_eventuallyEq hv)

theorem mass_second (hp : AnalyticAt ℝ (peak L) h) (d : H) :
    fderiv ℝ (fderiv ℝ (peak L)) h d d =
      2 * ‖d‖^2 * objective L h + 4 * ⟪h,d⟫ * fderiv ℝ (objective L) h d +
      mass h * fderiv ℝ (fderiv ℝ (objective L)) h d d := by
  have ho := analytic_objective hp
  have h₁ := (twice_inner_line h d).mul (along ho d)
  have h₂ := (mass_line h d).mul (first_deriv ho d)
  have hv : (fun t : ℝ => fderiv ℝ (peak L) (h+t • d) d) =ᶠ[𝓝 (0:ℝ)]
      ((fun t => 2 * ⟪h+t • d,d⟫) * (fun t => objective L (h+t • d)) +
        (fun t => mass (h+t • d)) * fun t => fderiv ℝ (objective L) (h+t • d) d) := by
    filter_upwards [(line_limit h d).eventually hp.eventually_analyticAt] with t ht using mass_first ht d
  have hx := (first_deriv hp d).unique ((h₁.add h₂).congr_of_eventuallyEq hv)
  simp only [zero_smul,add_zero] at hx
  linarith

end HeineShephard.Spectral.Variation
