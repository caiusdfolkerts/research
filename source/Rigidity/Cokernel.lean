module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace ProjectiveRigidity

/-- The final step of Lemma 5.2. Once the corner map on the *entire* right
kernel is known to be injective, it parametrizes the entire left kernel. -/
noncomputable def cornerEquivalence {K E F : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    (A : E →ₗ[K] F) (square : Module.finrank K E = Module.finrank K F)
    (corners : LinearMap.ker A →ₗ[K] LinearMap.ker A.dualMap)
    (inj : Function.Injective corners) : LinearMap.ker A ≃ₗ[K] LinearMap.ker A.dualMap := by
  refine LinearEquiv.ofInjectiveOfFinrankEq (K := K) (V := ↥A.ker) (V' := ↥A.dualMap.ker) corners inj ?_
  have h := A.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at h
  have := A.finrank_range_add_finrank_ker
  omega
end ProjectiveRigidity
