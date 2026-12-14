module
public import Rigidity.Perturbation
public import Mathlib.LinearAlgebra.Projection

@[expose] public section
noncomputable section
namespace ProjectiveRigidity
open Filter
open scoped Topology

/-- Injectivity modulo a fixed space of motions T and a fixed space of
allowed row values D. No dimension count on the rows is required. -/
theorem relativePerturbation {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A B : E →ₗ[ℝ] W) (T : Submodule ℝ E) (D : Submodule ℝ W)
    (trivial : ∀ u ∈ T, A u ∈ D ∧ B u ∈ D)
    (transverse : ∀ u v, A u ∈ D → B u - A v ∈ D → u ∈ T) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ≠ 0 → ∀ u, A u + t • B u ∈ D → u ∈ T := by
  obtain ⟨S,hS⟩ := T.exists_isCompl
  obtain ⟨R,hR⟩ := D.exists_isCompl
  let L := R.projection D hR.symm
  have test (w : W) : L w = 0 ↔ w ∈ D := Submodule.projection_apply_eq_zero_iff hR.symm
  let a := (L.comp (A.comp S.subtype)).toContinuousLinearMap
  let b := (L.comp (B.comp S.subtype)).toContinuousLinearMap
  have inj : ∀ u : S, a u = 0 → b u ∈ LinearMap.range a.toLinearMap → u = 0 := by
    rintro u hu ⟨v,hv⟩
    have mem : (u : E) ∈ T := by
      apply transverse u v ((test _).mp hu)
      apply (test _).mp
      rw [map_sub]
      exact sub_eq_zero.mpr hv.symm
    exact Subtype.ext (Submodule.disjoint_def.mp hS.disjoint u.val mem u.property)
  filter_upwards [singularBlockPerturbation a b inj] with t ht
  intro hn u hu
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (show u ∈ T ⊔ S from by rw [hS.sup_eq_top]; trivial)
  obtain ⟨va,vb⟩ := trivial v hv
  have zero : (⟨w,hw⟩ : S) = 0 := by
    apply ht hn
    change L (A w) + t • L (B w) = 0
    rw [← map_smul, ← map_add, test]
    rw [map_add, map_add, smul_add, add_add_add_comm] at hu
    exact (D.add_mem_iff_right (D.add_mem va (D.smul_mem t vb))).mp hu
  simpa [show w = 0 from congrArg Subtype.val zero] using hv

end ProjectiveRigidity
