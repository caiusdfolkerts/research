module
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
namespace ProjectiveRigidity

/-- Facet normal-velocity elimination in tangent coordinates (Lemma 2.2).
The columns of L are the vertex differences from the root, in the facet's
direction space. The covector b records the required normal velocity values.
Surjectivity expresses that the vertices affinely span the facet. -/
theorem eliminateFacetVelocity {I T : Type*} [AddCommGroup I] [Module ℝ I]
    [AddCommGroup T] [Module ℝ T] (L : I →ₗ[ℝ] T) (spanFacet : Function.Surjective L)
    (b : Module.Dual ℝ I) :
    (∃! w : Module.Dual ℝ T, w.comp L = b) ↔ ∀ i, L i = 0 → b i = 0 := by
  constructor
  · rintro ⟨w, rfl, _⟩ i hi
    simp [hi]
  · intro h
    have hb : b ∈ (LinearMap.ker L).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      exact h
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hb
    obtain ⟨w,hw⟩ := hb
    refine ⟨w,hw,?_⟩
    intro w' hw'
    ext x
    obtain ⟨i,rfl⟩ := spanFacet x
    exact LinearMap.congr_fun (hw'.trans hw.symm) i

end ProjectiveRigidity
