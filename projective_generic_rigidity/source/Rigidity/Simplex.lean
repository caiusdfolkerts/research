module
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
namespace ProjectiveRigidity
open scoped RealInnerProductSpace

/-- Complete simplex framework, with one vertex chosen as origin. The basis
vectors are the displacements to the remaining vertices; v gives their
velocities relative to the velocity of the origin. -/
theorem simplexBarRigidity {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype I] (e : Module.Basis I ℝ E) (v : I → E)
    (atOrigin : ∀ i, ⟪e i,v i⟫ = 0)
    (bars : ∀ i j, ⟪e i-e j,v i-v j⟫ = 0) :
    ∃ A : E →ₗ[ℝ] E, (∀ i, A (e i) = v i) ∧ ∀ x y, ⟪A x,y⟫ = -⟪x,A y⟫ := by
  classical
  let A := e.constr ℝ v
  have basisVal (i : I) : A (e i) = v i := e.constr_basis ℝ v i
  have basisSkew (i j : I) : ⟪A (e i),e j⟫ = -⟪e i,A (e j)⟫ := by
    have h := bars i j
    simp only [inner_sub_left, inner_sub_right, atOrigin] at h
    rw [basisVal, basisVal, real_inner_comm]
    linarith
  have one (i : I) (y : E) : ⟪A (e i),y⟫ = -⟪e i,A y⟫ := by
    conv_lhs => rw [← e.sum_repr y]
    conv_rhs => rw [← e.sum_repr y]
    simp only [map_sum, map_smul, mul_neg, inner_sum, real_inner_smul_right, basisSkew, Finset.sum_neg_distrib]
  refine ⟨A,basisVal,?_⟩
  intro x y
  conv_lhs => rw [← e.sum_repr x]
  conv_rhs => rw [← e.sum_repr x]
  simp only [map_sum, map_smul, mul_neg, sum_inner, real_inner_smul_left, one, Finset.sum_neg_distrib]
end ProjectiveRigidity
