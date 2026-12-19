module

public import HeineShephard.Curvature.Euclidean
public import HeineShephard.Curvature.Differential

/-!
# The compact family of admissible bodies

We use the ordinary inner support function and its unique extension by
positive homogeneity. Boundedness by the normalized radius is a statement
about the body itself.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open VolumePolynomials MvPolynomial Metric Filter Set
open scoped Topology RealInnerProductSpace

variable {n d : ℕ}

theorem isCompact_withinRadius (d : ℕ) : IsCompact {K : EBody d | WithinRadius K} :=
  isCompact_bodies_in_compact (isCompact_closedBall _ _)

theorem isCompact_withinRadius_tuple (n d : ℕ) :
    IsCompact {K : Fin n → EBody d | ∀ i, WithinRadius (K i)} := by
  simpa only [Set.pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq] using
    (isCompact_univ_pi fun _ : Fin n => isCompact_withinRadius d)

theorem abs_support_dist_le (K L : EBody d) (u : Sphere d) :
    |K.innerSupportFun u.val - L.innerSupportFun u.val| ≤ dist K L := by
  let f := InnerProductSpace.toDual ℝ (Euclid d) u.val
  have hnorm : ‖f‖ = 1 := by unfold f; rw [LinearIsometryEquiv.norm_map,
    norm_eq_of_mem_sphere u]
  rw [K.innerSupportFun_eq_supportFun_toDual, L.innerSupportFun_eq_supportFun_toDual,
    K.supportFun_def, L.supportFun_def]
  change |BodySupport.support K f - BodySupport.support L f| ≤ _
  have h₁ := BodySupport.support_le_add_norm_mul_dist K L f
  have h₂ := BodySupport.support_le_add_norm_mul_dist L K f
  rw [hnorm, one_mul] at h₁ h₂
  rw [dist_comm L K] at h₂
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr h₁, sub_le_iff_le_add'.mpr h₂⟩

end HeineShephard.Curvature
