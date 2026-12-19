module

public import HeineShephard.Factor.Centered

/-!
# From a two-sided tangent estimate to an operator-norm estimate

The linear term only needs to be odd. The sum of the errors at opposite
increments controls the diagonal of the Hessian. Polarization and the
parallelogram law preserve the constant when passing to operator norm.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral.CurvatureEstimate

open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : E → ℝ} {x : E}

def identityForm : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ

/-- A bilinear form representing the error from the expected Hessian −4I. -/
def adjusted (A : E → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ A) x + (4 : ℝ) • (identityForm (E := E))

theorem adjusted_apply (A : E → ℝ) (x u v : E) :
    adjusted A x u v = fderiv ℝ (fderiv ℝ A) x u v + 4 * ⟪u,v⟫ := rfl

theorem adjusted_symm (ha : AnalyticAt ℝ A x) (u v : E) :
    adjusted A x u v = adjusted A x v u := by
  rw [adjusted_apply, adjusted_apply, ha.contDiffAt.isSymmSndFDerivAt_of_omega.eq,
    real_inner_comm]

theorem adjusted_diagonal (ha : AnalyticAt ℝ A x) {D : E → ℝ} (hd : ∀ d, D (-d) = -D d)
    {C : ℝ} (he : ∀ᶠ y in 𝓝 x, |A y - A x - D (y - x) + 2 * ‖y - x‖^2| ≤ C * ‖y - x‖^2)
    (d : E) : |adjusted A x d d| ≤ 2 * C * ‖d‖^2 := by
  rw [adjusted_apply, real_inner_self_eq_norm_sq]
  refine le_of_tendsto ((difference_limit ha d).add_const (4 * ‖d‖^2)).abs ?_
  have ht (k : E) : Tendsto (fun t : ℝ => x + t • k) (𝓝[>] 0) (𝓝 x) := by
    have h : Tendsto (fun t : ℝ => x + t • k) (𝓝 0) (𝓝 x) := by
      simpa using (Peak.line_deriv x k 0).continuousAt.tendsto
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [(ht d).eventually he, (ht (-d)).eventually he, self_mem_nhdsWithin]
    with t hp hm ht'
  have ht0 : 0 < t := ht'
  simp only [add_sub_cancel_left, smul_neg, hd, norm_neg, norm_smul,
    Real.norm_of_nonneg ht0.le] at hp hm
  rw [abs_le, difference, smul_neg]
  constructor
  · rw [← sub_le_iff_le_add, le_div_iff₀ (sq_pos_of_pos ht0)]
    nlinarith [(abs_le.mp hp).1, (abs_le.mp hm).1]
  · rw [← le_sub_iff_add_le, div_le_iff₀ (sq_pos_of_pos ht0)]
    nlinarith [(abs_le.mp hp).2, (abs_le.mp hm).2]

theorem norm_le_of_diagonal {P : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ u v, P u v = P v u)
    {C : ℝ} (hc : 0 ≤ C) (hd : ∀ d, |P d d| ≤ C * ‖d‖^2) : ‖P‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hc fun u hu => ?_
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hc fun v hv => ?_
  have h := (abs_sub (P (u+v) (u+v)) (P (u-v) (u-v))).trans (add_le_add (hd _) (hd _))
  have h₁ : P (u+v) (u+v) - P (u-v) (u-v) = 4 * P u v := by
    simp only [map_add, map_sub, add_apply, sub_apply, hs v u]
    ring
  rw [h₁, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← mul_add,
    parallelogram_law_with_norm ℝ, hu, hv] at h
  rw [Real.norm_eq_abs]
  linarith

theorem adjusted_bound (ha : AnalyticAt ℝ A x) {D : E → ℝ} (hd : ∀ d, D (-d) = -D d)
    {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ᶠ y in 𝓝 x, |A y - A x - D (y - x) + 2 * ‖y - x‖^2| ≤ C * ‖y - x‖^2) :
    ‖adjusted A x‖ ≤ 2 * C :=
  norm_le_of_diagonal (adjusted_symm ha) (by positivity) (adjusted_diagonal ha hd he)

/-- Use the normed-space instances of the bilinear form before specializing
to a concrete closed subspace of L². -/
def hessianError (A : E → ℝ) (x : E) := ‖adjusted A x‖

end HeineShephard.Spectral.CurvatureEstimate
