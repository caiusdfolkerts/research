module

public import HeineShephard.Factor.PeakGradient
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The second derivative from a centred difference

For an analytic real-valued function on a real Hilbert space we take
the second difference in an arbitrary direction. The difference of
the two first derivatives has the required limit after division by 2t.
One application of l'Hôpital's rule recovers the Hessian diagonal.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral.CurvatureEstimate

open Filter Set
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : E → ℝ} {x : E}

def difference (A : E → ℝ) (x d : E) (t : ℝ) :=
  A (x + t • d) + A (x + t • (-d)) - 2 * A x

def rate (A : E → ℝ) (x d : E) (t : ℝ) :=
  fderiv ℝ A (x + t • d) d + fderiv ℝ A (x + t • (-d)) (-d)

theorem along (ha : AnalyticAt ℝ A x) (d : E) :
    ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun u => A (x + u • d)) (fderiv ℝ A (x + t • d) d) t := by
  have ht : Tendsto (fun t : ℝ => x + t • d) (𝓝 0) (𝓝 x) := by
    simpa using (Peak.line_deriv x d 0).continuousAt.tendsto
  filter_upwards [ht.eventually ha.eventually_analyticAt] with t h
  exact h.differentiableAt.hasFDerivAt.comp_hasDerivAt t (Peak.line_deriv x d t)

theorem difference_deriv (ha : AnalyticAt ℝ A x) (d : E) :
    ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (difference A x d) (rate A x d t) t := by
  filter_upwards [along ha d, along ha (-d)] with t hp hm
  exact (hp.add hm).sub_const (2 * A x)

theorem first_deriv (ha : AnalyticAt ℝ A x) (d : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ A (x + t • d) d) (fderiv ℝ (fderiv ℝ A) x d d) 0 := by
  have hd := ha.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (Peak.line_deriv x d 0) (by simp)
  simpa using! hd.clm_apply (hasDerivAt_const (0 : ℝ) d)

theorem rate_deriv (ha : AnalyticAt ℝ A x) (d : E) :
    HasDerivAt (rate A x d) (2 * fderiv ℝ (fderiv ℝ A) x d d) 0 := by
  have h := (first_deriv ha d).add (first_deriv ha (-d))
  rw [map_neg, map_neg, neg_apply, neg_neg, ← two_mul] at h
  exact h

theorem difference_limit (ha : AnalyticAt ℝ A x) (d : E) :
    Tendsto (fun t : ℝ => difference A x d t / t^2) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ A) x d d)) := by
  have h := difference_deriv ha d
  have h0 : difference A x d 0 = 0 := by simp [difference, two_mul]
  have h1 : rate A x d 0 = 0 := by simp [rate]
  have ht : Tendsto (difference A x d) (𝓝 0) (𝓝 0) := by
    simpa only [h0] using h.self_of_nhds.continuousAt.tendsto
  have ht' : Tendsto (fun t : ℝ => t^2) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).pow 2
  refine HasDerivAt.lhopital_zero_nhdsGT (g' := fun t => 2*t)
    (h.filter_mono nhdsWithin_le_nhds) ?_ ?_
    (ht.mono_left nhdsWithin_le_nhds) (ht'.mono_left nhdsWithin_le_nhds) ?_
  · exact Eventually.of_forall fun t => by simpa using! (hasDerivAt_id' t).pow 2
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (mul_pos (by norm_num) ht).ne'
  have hr := (rate_deriv ha d).tendsto_slope_zero_right.div_const 2
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hr
  refine hr.congr (fun t => ?_)
  simp only [zero_add, h1, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  ring

end HeineShephard.Spectral.CurvatureEstimate
