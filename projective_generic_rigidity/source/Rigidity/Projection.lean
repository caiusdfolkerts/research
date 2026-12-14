module
public import Rigidity.EdgeRotation
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Pi

@[expose] public section
namespace ProjectiveRigidity
open Matrix Module

/-- One affine chart simultaneously avoids every vertex and separates the
three prescribed radial edge planes in Lemma 6.1. The three extra vectors
are directions of the pairwise plane intersections. -/
theorem projectionFunctional {V : Type*} [Finite V] (p : V → Vec3)
    (c : Fin 3 → Vec3) (hp : ∀ i, p i ≠ 0) (hc : ∀ i, c i ≠ 0) :
    ∃ h : Vec3, (∀ i, p i ⬝ᵥ h ≠ 0) ∧ ∀ i, c i ⬝ᵥ h ≠ 0 := by
  classical
  let all : V ⊕ Fin 3 → Vec3 := Sum.elim p c
  have nz (i) : all i ≠ 0 := by cases i with
    | inl i => exact hp i
    | inr i => exact hc i
  obtain ⟨L,hL⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) all nz
  let h : Vec3 := fun k => L (fun j => if k = j then 1 else 0)
  have rep (v : Vec3) : L v = v ⬝ᵥ h := L.pi_apply_eq_sum_univ v
  refine ⟨h,fun i => ?_,fun i => ?_⟩
  · simpa [all,rep] using hL (.inl i)
  · simpa [all,rep] using hL (.inr i)

/-- The common direction of two planes perpendicular to n and m is excluded
by a chart whose functional is nonzero on n×m. -/
theorem distinctProjectedDirections (h n m a b : Vec3)
    (intersection : (n ⨯₃ m) ⬝ᵥ h ≠ 0)
    (ha : h ⬝ᵥ a = 0) (na : n ⬝ᵥ a = 0) (mb : m ⬝ᵥ b = 0)
    (aa : a ⬝ᵥ a ≠ 0) (bb : b ⬝ᵥ b ≠ 0) : a ⨯₃ b ≠ 0 := by
  intro hab
  have ba : b ⨯₃ a = 0 := by rw [← cross_anticomm,hab,neg_zero]
  have ma : m ⬝ᵥ a = 0 := by
    conv_lhs => rw [parallelAxis b a bb ba, dotProduct_smul, mb, smul_zero]
  have ortho : (n ⨯₃ m) ⨯₃ a = 0 := by simp [cross_cross_eq_smul_sub_smul,na,ma]
  have axis : a ⨯₃ (n ⨯₃ m) = 0 := by rw [← cross_anticomm,ortho,neg_zero]
  have par := parallelAxis a (n ⨯₃ m) aa axis
  apply intersection
  conv_lhs => rw [par,smul_dotProduct,dotProduct_comm a h,ha,smul_zero]
end ProjectiveRigidity
