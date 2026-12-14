module
public import Mathlib.Topology.Irreducible
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
namespace ProjectiveRigidity
open Set Filter
open scoped Topology

/-- A single nonvanishing determinant on the interpolation line suffices
for all sufficiently small nonzero parameters. -/
theorem nearIdentityWitness (p : Polynomial ℝ) (h : p.eval 1 ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), p.eval t ≠ 0 := by
  have hp : p ≠ 0 := by rintro rfl; simp at h
  exact (Polynomial.eventually_eval_ne_zero_cofinite hp).filter_mono (nhdsNE_le_cofinite _)

/-- Component argument of §8 in the Zariski topology. C is the convex locus,
R its rigid realizations, Z one component, D the union of the others. -/
theorem componentGenericRank {X : Type*} [TopologicalSpace X]
    (C R Z D : Set X) (rank : X → ℕ) (r : ℕ)
    (hRC : R ⊆ C) (approx : C ⊆ closure R)
    (hZ : Z ⊆ closure C) (cover : C ⊆ Z ∪ D) (exclusive : ¬ Z ⊆ D)
    (closedD : IsClosed D) (irr : IsPreirreducible Z)
    (upper : ∀ x ∈ C, rank x ≤ r) (lower : ∀ x ∈ R, r ≤ rank x)
    (closedUpper : IsClosed {x | rank x ≤ r}) (openLower : IsOpen {x | r ≤ rank x}) :
    ∃ U : Set X, IsOpen U ∧ (Z ∩ U).Nonempty ∧ Z ⊆ closure (Z ∩ U) ∧
      ∀ x ∈ Z ∩ U, rank x = r := by
  have RD : ¬ R ⊆ D := by
    intro h
    have hCD := approx.trans (closure_minimal h closedD)
    exact exclusive (hZ.trans (closure_minimal hCD closedD))
  obtain ⟨x, hx, hd⟩ := Set.not_subset.mp RD
  have hxZ := (cover (hRC hx)).resolve_right hd
  have meets : (Z ∩ {y | r ≤ rank y}).Nonempty := ⟨x,hxZ,lower x hx⟩
  refine ⟨_, openLower, meets, subset_closure_inter_of_isPreirreducible_of_isOpen irr
    openLower meets, ?_⟩
  intro y hy
  exact Nat.le_antisymm (closure_minimal (fun _ hx => upper _ hx) closedUpper (hZ hy.1)) hy.2

end ProjectiveRigidity
