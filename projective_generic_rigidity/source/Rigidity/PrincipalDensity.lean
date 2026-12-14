module
public import Rigidity.ComponentDensity
public import Mathlib.Order.Zorn

@[expose] public section
noncomputable section
namespace ProjectiveRigidity
open Set MvPolynomial
variable {I : Type*} {Z C : Set (I → ℝ)}

theorem closure_subset_closed {A B : Set (I → ℝ)} (le : A ⊆ B)
    (cl : realZariskiClosure B = B) : realZariskiClosure A ⊆ B :=
  (realClosure_mono le).trans cl.le

/-- A nonempty principal open of an irreducible real algebraic set is
dense even after restricting to any Zariski-dense set of witnesses. -/
theorem principal_dense (irr : algebraicallyIrreducible Z) (p : MvPolynomial I ℝ)
    (nonzero : ∃ x ∈ Z, eval x p ≠ 0) (sub : C ⊆ Z) (dense : Z ⊆ realZariskiClosure C) :
    realZariskiClosure {x | x ∈ C ∧ eval x p ≠ 0} = Z := by
  let A := {x | x ∈ C ∧ eval x p ≠ 0}
  let B := {x : I → ℝ | eval x p = 0}
  have cover : C ⊆ A ∪ B := by
    intro x hx
    by_cases h : eval x p = 0
    · exact .inr h
    · exact .inl ⟨hx,h⟩
  have split := dense.trans ((realClosure_mono cover).trans (realClosure_union A B))
  refine Subset.antisymm (closure_subset_closed (fun x hx => sub hx.1) irr.2.1) ?_
  refine (irr.2.2 _ _ (realClosure_idem A) (realClosure_idem B) split).resolve_right ?_
  obtain ⟨x,hx,hp⟩ := nonzero
  exact fun h => hp (h hx p (fun y hy => hy))

/-- Each point of a real algebraic set belongs to an irreducible
component in the sense used in Theorem 1.2. -/
theorem component_through {x : I → ℝ} (closed : realZariskiClosure C = C) (hx : x ∈ C) :
    ∃ Z, isRealComponent Z C ∧ x ∈ Z := by
  let S := {Y : Set (I → ℝ) | algebraicallyIrreducible Y ∧ Y ⊆ C}
  let X := realZariskiClosure {x}
  have mem : x ∈ X := subset_realClosure _ (mem_singleton x)
  have first : X ∈ S := by
    refine ⟨⟨⟨x,mem⟩,realClosure_idem _,?_⟩,
      closure_subset_closed (singleton_subset_iff.mpr hx) closed⟩
    intro A B ha hb cover
    exact (cover mem).imp (fun a => closure_subset_closed (singleton_subset_iff.mpr a) ha)
      (fun b => closure_subset_closed (singleton_subset_iff.mpr b) hb)
  have bound (chain : Set (Set (I → ℝ))) (le : chain ⊆ S)
      (total : IsChain (· ⊆ ·) chain) (ne : chain.Nonempty) :
      ∃ U ∈ S, ∀ T ∈ chain, T ⊆ U := by
    let U := realZariskiClosure (⋃₀ chain)
    have each (T) (ht : T ∈ chain) : T ⊆ U :=
      (subset_sUnion_of_mem ht).trans (subset_realClosure _)
    obtain ⟨T,ht⟩ := ne
    refine ⟨U,⟨⟨(le ht).1.1.mono (each T ht),realClosure_idem _,?_⟩,
      closure_subset_closed (sUnion_subset fun _ h => (le h).2) closed⟩,each⟩
    intro A B ha hb cover
    have parts (Y) (hy : Y ∈ chain) : Y ⊆ A ∨ Y ⊆ B :=
      (le hy).1.2.2 A B ha hb ((each Y hy).trans cover)
    by_cases all : ∀ Y ∈ chain, Y ⊆ A
    · exact .inl (closure_subset_closed (sUnion_subset all) ha)
    push Not at all
    obtain ⟨Y,hy,hn⟩ := all
    right
    apply closure_subset_closed _ hb
    refine sUnion_subset fun R hr => ?_
    rcases total.total hr hy with small | large
    · exact small.trans ((parts Y hy).resolve_left hn)
    · exact (parts R hr).resolve_left fun h => hn (large.trans h)
  obtain ⟨Z,hZ,hmax⟩ := zorn_subset_nonempty S bound X first
  exact ⟨Z,⟨hmax.1.1,hmax.1.2,fun Y hY sub le => (hmax.2 ⟨hY,le⟩ sub).antisymm sub⟩,hZ mem⟩

end ProjectiveRigidity
