module

public import HeineShephard.Curvature.Completion
public import HeineShephard.Curvature.Directions
public import Mathlib.Analysis.Real.Sqrt

/-!
# Passing the probe and volume inequalities to their limits

Finite constraints are imposed at a countable dense family of probes. Their
closedness gives positivity throughout the sphere for each fixed approximation.
The coefficient inequalities give convergence with no compactness hypothesis
on the approximants.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open VolumePolynomials MvPolynomial Filter Set
open scoped Topology

variable {n d : ℕ}

theorem isClosed_admissibleAt (p : MvPolynomial (Fin d) ℝ) :
    IsClosed {u | AdmissibleAt p u} := by
  simp only [AdmissibleAt, Set.ofPred_and, curvatureAt_psd_iff, Set.ofPred_forall]
  refine (isClosed_le continuous_const p.continuous_eval).inter
    ((isClosed_le p.continuous_eval continuous_const).inter (isClosed_iInter fun s => ?_))
  simp only [curvatureAt, ← map_principalMinor]
  exact isClosed_le continuous_const (MvPolynomial.continuous_eval _)

namespace Tables

/-- The rational probes, after embedding in ℝᵈ, are dense on the unit sphere. -/
def DenseProbes (B : Tables d) : Prop :=
  ∀ u : Sphere d, (fun i => u.val i) ∈ closure (range (fun j : ℕ => B.point ℝ (j + 1)))

variable {B : Tables d} {c : Coefficients n d} {y : B.Moments n}

theorem Compatible.admissible (h : B.Compatible c y) (hB : B.DenseProbes)
    (i : Fin n) {k : ℕ} (hk : 0 < k) : Admissible (B.candidate (y i) k) := by
  intro u
  refine closure_minimal ?_ (isClosed_admissibleAt _) (hB u)
  rintro _ ⟨j, rfl⟩
  exact h.support i k hk _ (Nat.succ_pos j)

def prediction (B : Tables d) (y : B.Moments n) (k : ℕ) : Coefficients n d :=
  fun a => predicted (fun i => B.candidate (y i) k) (exponent a)

/-- Passage to the limit in (4.8), with all monomial coefficients at once. -/
theorem Compatible.tendsto_prediction (h : B.Compatible c y)
    (hε : Tendsto (fun k => (B.errorSq k : ℝ)) atTop (𝓝 0)) :
    Tendsto (B.prediction y) atTop (𝓝 c) := by
  apply tendsto_pi_nhds.mpr
  intro a
  have hbound : Tendsto (fun k => ((tolerance d : ℝ) ^ 2 * (B.errorSq k : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hε.const_mul ((tolerance d : ℝ) ^ 2)
  have hsq : Tendsto (fun k => (c a - B.prediction y k a) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact h.volume k hk a
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs, Real.dist_eq, abs_sub_comm (c a)]
    using hsq.sqrt

end Tables
end HeineShephard.Curvature
