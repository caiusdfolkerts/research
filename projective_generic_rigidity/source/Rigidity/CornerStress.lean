module
public import Rigidity.Polarization

@[expose] public section
namespace ProjectiveRigidity
open Matrix

/-- The local stress-flex identity (5.5). The facets at the vertex are ordered
cyclically. Edge i separates facet i from facet next(i). -/
theorem cornerStress {I : Type*} [Fintype I] (next : Equiv.Perm I)
    (p r : Vec3) (q normal : I → Vec3) (t M : I → ℝ) (m : ℝ)
    (eqm : m • p + ∑ i, M i • q i = 0)
    (polar : ∀ i, normal i - normal (next i) = M i • (p ⨯₃ q i)) :
    ∑ i, (t i-t (next.symm i)) • normal i =
      m • (r ⨯₃ p) + ∑ i, M i • ((r+t i • p) ⨯₃ q i) := by
  have shift : ∑ i, t (next.symm i) • normal i = ∑ i, t i • normal (next i) := by
    simpa using Equiv.sum_comp next.symm (fun i => t i • normal (next i))
  have rot := congrArg (fun y => r ⨯₃ y) eqm
  simp only [map_add,map_smul,map_sum,map_zero] at rot
  calc
    _ = ∑ i, t i • (normal i-normal (next i)) := by
      simp only [sub_smul, smul_sub, Finset.sum_sub_distrib, shift]
    _ = ∑ i, M i • (t i • (p ⨯₃ q i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [polar,smul_comm]
    _ = _ := by
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        smul_add,Finset.sum_add_distrib,← add_assoc,rot,zero_add]
end ProjectiveRigidity
