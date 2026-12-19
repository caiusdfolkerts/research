module

public import HeineShephard.Curvature.Center

/-!
# Membership of the Steiner point

Pair u with its reflection through x⊥. Subadditivity bounds the sum of
the two contributions to the x-coordinate of the Steiner point. Integrating
the square of the normal coordinate gives the factor 1/d exactly.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MeasureTheory Metric Matrix.OrthogonalGroup
open scoped RealInnerProductSpace

variable {d : ℕ}

private theorem support_difference (K : EBody d) (x u v : Sphere d) {c : ℝ} (hc : 0 ≤ c)
    (he : u.val = v.val + c • x.val) :
    support K u - support K v ≤ c * support K x := by
  unfold support
  apply sub_le_iff_le_add'.mpr
  rw [he, ← K.innerSupportFun_smul_of_nonneg _ hc]
  exact K.innerSupportFun_add_le _ _

private theorem support_pair (K : EBody d) (x u v : Sphere d)
    (he : v.val = u.val - (2 * ⟪x.val, u.val⟫) • x.val) :
    ⟪x.val, u.val⟫ * support K u + ⟪x.val, v.val⟫ * support K v ≤
      (2 * support K x) * (⟪x.val, u.val⟫ * ⟪x.val, u.val⟫) := by
  have hh : ⟪x.val, v.val⟫ = -⟪x.val, u.val⟫ := by
    rw [he, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere x]
    ring
  rw [hh]
  rcases le_total 0 ⟪x.val, u.val⟫ with h | h
  · have hb := support_difference K x u v (c := 2 * ⟪x.val, u.val⟫)
      (by positivity) (by rw [he, sub_add_cancel])
    linarith only [mul_le_mul_of_nonneg_left hb h]
  · have hb := support_difference K x v u (c := -(2 * ⟪x.val, u.val⟫))
      (by linarith) (by rw [he, neg_smul, sub_eq_add_neg])
    linarith only [mul_le_mul_of_nonneg_left hb (neg_nonneg.mpr h)]

private theorem exists_reflection (x : Sphere d) :
    ∃ A : Rotation d, ∀ u : Sphere d, (actSphere A u).val =
      u.val - (2 * ⟪x.val, u.val⟫) • x.val := by
  obtain ⟨A, he⟩ := toLinearIsometryEquiv_surjective d (ℝ ∙ x.val)ᗮ.reflection
  refine ⟨A, fun u => ?_⟩
  rw [coe_actSphere, he, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, norm_eq_of_mem_sphere x, neg_sub]
  simp [two_smul, mul_smul]

theorem steiner_le_support (hd : 0 < d) (K : EBody d) (x : Sphere d) :
    ⟪steiner K, x.val⟫ ≤ support K x := by
  obtain ⟨A, hA⟩ := exists_reflection x
  let f := fun u : Sphere d => ⟪x.val, u.val⟫ * support K u
  let g := fun u : Sphere d => (2 * support K x) * (⟪x.val, u.val⟫ * ⟪x.val, u.val⟫)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hi : Integrable f (σ d) := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun u => f (actSphere A u)) (σ d) :=
    (hf.comp (continuous_actSphere_right A)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := integral_mono (hi.add hj) (hg.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun u => support_pair K x u _ (hA u))
  have hm : (σ d).map (actSphere A) = σ d := (measurePreserving_actSphere A).map_eq
  have hr : (∫ u, f (actSphere A u) ∂σ d) = ∫ u, f u ∂σ d := by
    rw [← integral_map (continuous_actSphere_right A).aemeasurable hf.aestronglyMeasurable, hm]
  simp only [Pi.add_apply] at h
  rw [integral_add hi hj, hr] at h
  unfold g at h
  rw [integral_const_mul, sphere_inner_product, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere x, one_pow] at h
  have hd' : (0 : ℝ) < d := by positivity
  rw [steiner_inner]
  change d * (∫ u, f u ∂σ d) ≤ support K x
  field_simp at h
  linarith

theorem steiner_mem (hd : 0 < d) (K : EBody d) : steiner K ∈ K := by
  change steiner K ∈ (K : Set (Euclid d))
  rw [ConvexBody.coe_eq_halfspaces]
  intro v
  by_cases hv : v = 0
  · simp [hv, ConvexBody.innerSupportFun_zero]
  have h := mul_le_mul_of_nonneg_left (steiner_le_support hd K (unitDir hv)) (norm_nonneg v)
  rw [← real_inner_smul_right] at h
  change ⟪steiner K, ‖v‖ • direction v⟫ ≤ ‖v‖ * K.innerSupportFun (direction v) at h
  rwa [norm_mul_direction, ← support_direction] at h

end HeineShephard.Curvature
