module
public import Rigidity.PolarStress
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Pi

@[expose] public section
noncomputable section
namespace ProjectiveRigidity
open Matrix Module

/-- Compatible data on a facet extend to a support vector, including for
nonsimplicial facets. Dependencies here are ordinary linear dependencies
among the vertex rays of a support-one face. -/
theorem supportVector {I : Type*} [Fintype I] (p : I → Vec3) (h : I → ℝ)
    (compatible : ∀ l : I → ℝ, ∑ i, l i • p i = 0 → ∑ i, l i * h i = 0) :
    ∃ a : Vec3, ∀ i, p i ⬝ᵥ a = h i := by
  classical
  let L : (I → ℝ) →ₗ[ℝ] Vec3 :=
    { toFun := fun l => ∑ i, l i • p i
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [mul_smul,Finset.smul_sum] }
  let H : Dual ℝ (I → ℝ) :=
    { toFun := fun l => ∑ i, l i*h i
      map_add' := by intros; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [mul_assoc,Finset.mul_sum] }
  have hH : H ∈ L.ker.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    exact compatible
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hH
  obtain ⟨A,hA⟩ := hH
  refine ⟨fun k => A (fun j => if k = j then 1 else 0), fun i => ?_⟩
  have hi := LinearMap.congr_fun hA (fun j => if i = j then 1 else 0)
  change A (∑ j, (if i = j then (1:ℝ) else 0) • p j) =
    ∑ j, (if i = j then (1:ℝ) else 0)*h j at hi
  simp [ite_smul,ite_mul] at hi
  simpa [dotProduct,← hi] using (A.pi_apply_eq_sum_univ (p i)).symm

namespace PolarBoundary
variable {V F : Type*} [Fintype V] (P : PolarBoundary V F)
def labels (f : F) := {i : V // ∃ j, P.face i j = f}
noncomputable instance (f : F) : Fintype (P.labels f) := by
  classical unfold labels; infer_instance

theorem liftSupport (h : V → ℝ)
    (compatible : ∀ f (l : P.labels f → ℝ), ∑ i, l i • P.p i.val = 0 →
      ∑ i, l i*h i.val = 0) :
    ∃ a : P.Support, a.value = h := by
  classical
  have ex (f : F) := supportVector (fun i : P.labels f => P.p i.val)
    (fun i => h i.val) (compatible f)
  choose corner works using ex
  exact ⟨⟨h,corner,fun i j => works (P.face i j) ⟨i,j,rfl⟩⟩,rfl⟩

end PolarBoundary
end ProjectiveRigidity
