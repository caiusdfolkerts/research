module
public import Rigidity.Components
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section
noncomputable section
namespace ProjectiveRigidity
open Set MvPolynomial
variable {I : Type*} {A B C Z : Set (I → ℝ)}

theorem subset_realClosure (A : Set (I → ℝ)) : A ⊆ realZariskiClosure A :=
  fun x hx _ h => h x hx

theorem realClosure_mono (h : A ⊆ B) : realZariskiClosure A ⊆ realZariskiClosure B :=
  fun _ hx p hp => hx p fun y hy => hp y (h hy)

theorem realClosure_idem (A : Set (I → ℝ)) :
    realZariskiClosure (realZariskiClosure A) = realZariskiClosure A :=
  Subset.antisymm (fun _ hx p hp => hx p fun _ hy => hy p hp) (subset_realClosure _)

theorem realClosure_union (A B : Set (I → ℝ)) :
    realZariskiClosure (A ∪ B) ⊆ realZariskiClosure A ∪ realZariskiClosure B := by
  intro x hx
  by_cases ha : x ∈ realZariskiClosure A
  · exact Or.inl ha
  change ¬ ∀ p : MvPolynomial I ℝ, (∀ y ∈ A, eval y p = 0) → eval x p = 0 at ha
  push Not at ha
  obtain ⟨p,hp,hx'⟩ := ha
  right
  intro q hq
  have h := hx (p*q) (by
    rintro y (hy|hy)
    · rw [map_mul, hp y hy, zero_mul]
    · rw [map_mul, hq y hy, mul_zero])
  rw [map_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hx'

private def vanish (A : Set (I → ℝ)) : Ideal (MvPolynomial I ℝ) where
  carrier := {p | ∀ x ∈ A, eval x p = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq x hx
    rw [map_add, hp x hx, hq x hx, add_zero]
  smul_mem' := by
    intro p q hq x hx
    rw [smul_eq_mul, map_mul, hq x hx, mul_zero]

/-- Minimize the closure of a subset of C whose closure contains Z.
Irreducibility of Z forces that minimal closure to be irreducible too. -/
theorem component_density [Finite I] (h : isRealComponent Z (realZariskiClosure C)) :
    Z ⊆ realZariskiClosure (C ∩ Z) := by
  let ideals : Set (Ideal (MvPolynomial I ℝ)) :=
    {J | ∃ S ⊆ C, Z ⊆ realZariskiClosure S ∧ vanish S = J}
  have ne : ideals.Nonempty := ⟨_, C, Subset.rfl, h.2.1, rfl⟩
  obtain ⟨_, ⟨S, hSC, hZS, rfl⟩, maximal⟩ :=
    set_has_maximal_iff_noetherian.mpr (by infer_instance) ideals ne
  have minimal (T : Set (I → ℝ)) (ht : T ⊆ S) (hz : Z ⊆ realZariskiClosure T) :
      realZariskiClosure S ⊆ realZariskiClosure T := by
    have le : vanish S ≤ vanish T := fun _ hp x hx => hp x (ht hx)
    have rev : vanish T ≤ vanish S := by
      by_contra hn
      exact maximal (vanish T) ⟨T, ht.trans hSC, hz, rfl⟩ (lt_of_le_not_ge le hn)
    exact fun _ hx p hp => hx p (rev hp)
  have irr : algebraicallyIrreducible (realZariskiClosure S) := by
    refine ⟨h.1.1.mono hZS, realClosure_idem _, ?_⟩
    intro A B ha hb cover
    have split : S ⊆ (S ∩ A) ∪ (S ∩ B) := by
      intro x hx
      rcases cover (subset_realClosure S hx) with a | b
      · exact Or.inl ⟨hx,a⟩
      · exact Or.inr ⟨hx,b⟩
    have sub := hZS.trans ((realClosure_mono split).trans (realClosure_union _ _))
    rcases h.1.2.2 _ _ (realClosure_idem _) (realClosure_idem _) sub with a | b
    · exact Or.inl ((minimal _ inter_subset_left a).trans
        ((realClosure_mono inter_subset_right).trans ha.le))
    · exact Or.inr ((minimal _ inter_subset_left b).trans
        ((realClosure_mono inter_subset_right).trans hb.le))
  have eq := h.2.2 _ irr hZS (realClosure_mono hSC)
  exact hZS.trans (realClosure_mono (subset_inter hSC ((subset_realClosure S).trans eq.le)))

/-- A dense set of witnesses of exact nullity meets every component.
A nonzero minor at one such witness suffices on that component. -/
theorem Framework.genericComponent_of_dense {d : ℕ} {V F : Type*}
    [Fintype V] [Fintype F] (P : Framework d V F) (k : ℕ)
    (dense : P.componentLocus = realZariskiClosure
      {x | (P.atCoordinates x).ConvexRealization ∧ (P.atCoordinates x).nullity = k})
    (lower : ∀ x ∈ P.componentLocus, k ≤ (P.atCoordinates x).nullity)
    (minor : ∀ x, (P.atCoordinates x).nullity = k →
      ∃ p : MvPolynomial (Framework.Coordinates d V F) ℝ, eval x p ≠ 0 ∧
        ∀ y, eval y p ≠ 0 → (P.atCoordinates y).nullity ≤ k) :
    P.GenericComponentNullity k := by
  intro Z hZ
  obtain ⟨z,hz⟩ := hZ.1.1
  have hz' := component_density (dense ▸ hZ : isRealComponent Z
    (realZariskiClosure {x | (P.atCoordinates x).ConvexRealization ∧
      (P.atCoordinates x).nullity = k})) hz
  have existsPoint : ∃ x ∈ Z, (P.atCoordinates x).nullity = k := by
    by_contra! hn
    have contra := hz' 1 (fun x hx => (hn x hx.2 hx.1.2).elim)
    simp at contra
  obtain ⟨x,hx,he⟩ := existsPoint
  obtain ⟨p,hp,hu⟩ := minor x he
  exact ⟨p, ⟨x,hx,hp⟩, fun y hy hpy =>
    Nat.le_antisymm (hu y hpy) (lower y (hZ.2.1 hy))⟩

end ProjectiveRigidity
