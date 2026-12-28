module
public import Rigidity.Statements
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Framework
open scoped RealInnerProductSpace
open Module
variable {d : ℕ} {V F : Type*} (P : Framework d V F)

theorem facetDirections (h : P.ConvexRealization) (f : F) :
    vectorSpan ℝ (P.p '' P.facetLabels f) = (innerₗ _ (P.a f)).ker := by
  obtain ⟨unit,eq,dim⟩ := h.2.2.2.2.2.1 f
  have nz : innerₗ _ (P.a f) ≠ 0 := by
    intro hz
    have zero := LinearMap.congr_fun hz (P.a f)
    simp only [innerₗ_apply_apply, LinearMap.zero_apply, inner_self_eq_zero] at zero
    simp [zero] at unit
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [vectorSpan_eq_span_vsub_set_right ℝ
      (Set.mem_image_of_mem P.p (show P.root f ∈ P.facetLabels f from P.root_incident f)),
      Submodule.span_le]
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    have hr : P.root f ∈ P.facetLabels f := P.root_incident f
    rw [eq] at hi hr
    change ⟪P.a f, P.p i - P.p (P.root f)⟫ = 0
    rw [inner_sub_right, sub_eq_zero]
    exact le_antisymm (hr i) (hi _)
  · have rank := Module.Dual.finrank_ker_add_one_of_ne_zero nz
    rw [show finrank ℝ (Space d) = d by simp [Space]] at rank
    omega

theorem motion_of_stationary_vertices (h : P.ConvexRealization)
    {v : Velocities d V F} (hv : P.IsMotion v) (zero : v.1 = 0) : v = 0 := by
  refine Prod.ext zero (funext fun f => ?_)
  have tangent : v.2 f ∈ vectorSpan ℝ (P.p '' P.facetLabels f) := by
    rw [P.facetDirections h f]
    exact hv.2.2 f
  have orth : vectorSpan ℝ (P.p '' P.facetLabels f) ≤ (innerₗ _ (v.2 f)).ker := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ
      (Set.mem_image_of_mem P.p (show P.root f ∈ P.facetLabels f from P.root_incident f)),
      Submodule.span_le]
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    change ⟪v.2 f, P.p i - P.p (P.root f)⟫ = 0
    simpa [zero] using hv.2.1 f i hi
  exact inner_self_eq_zero.mp (show ⟪v.2 f,v.2 f⟫ = 0 from orth tangent)

theorem vertexProjection_injective (h : P.ConvexRealization) :
    Function.Injective (fun v : P.motions => v.val.1) := by
  intro u v he
  apply Subtype.ext
  exact sub_eq_zero.mp (P.motion_of_stationary_vertices h
    (v := u.val - v.val) (P.motions.sub_mem u.property v.property) (sub_eq_zero.mpr he))

end ProjectiveRigidity.Framework
