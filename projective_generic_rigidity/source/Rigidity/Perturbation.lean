module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Tactic

@[expose] public section
namespace ProjectiveRigidity
open Set Filter Metric
open scoped Topology

/-- The injectivity conclusion of the singular-block perturbation lemma (7.1).
The hypothesis says the induced kernel-to-cokernel derivative is injective. -/
theorem singularBlockPerturbation {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : E →L[ℝ] F)
    (transverse : ∀ v, A v = 0 → B v ∈ LinearMap.range A.toLinearMap → v = 0) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ≠ 0 → ∀ v, A v + t • B v = 0 → v = 0 := by
  let S := sphere (0 : E) 1
  let bad : Set (ℝ × S) := {p | A p.2.val + p.1 • B p.2.val = 0 ∧
    B p.2.val ∈ LinearMap.range A.toLinearMap}
  have closedBad : IsClosed bad := by
    apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact (LinearMap.range A.toLinearMap).closed_of_finiteDimensional.preimage (by fun_prop)
  have hc := isClosedMap_fst_of_compactSpace bad closedBad
  have avoids : (0 : ℝ) ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨t,v⟩, hv, rfl⟩
    change A v.val + (0 : ℝ) • B v.val = 0 ∧ _ at hv
    have h := transverse v.val (by simpa using hv.1) hv.2
    have hs := v.property
    simp [S, h] at hs
  filter_upwards [hc.isOpen_compl.mem_nhds avoids] with t ht
  intro hne v h
  by_contra hv
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : w ∈ S := by simp [S, w, norm_smul, hn]
  have hwEq : A w + t • B w = 0 := by
    simpa [w, smul_add, smul_comm t] using congrArg (‖v‖⁻¹ • ·) h
  have rangeMem : B w ∈ LinearMap.range A.toLinearMap := by
    refine ⟨(-t⁻¹) • w, ?_⟩
    have heq := eq_neg_of_add_eq_zero_left hwEq
    simp [heq, smul_smul, hne]
  exact ht ⟨(t, ⟨w,hw⟩), ⟨hwEq, rangeMem⟩, rfl⟩
end ProjectiveRigidity
