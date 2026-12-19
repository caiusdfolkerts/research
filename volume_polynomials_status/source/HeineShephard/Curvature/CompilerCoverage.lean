module

public import HeineShephard.Curvature.CompilerBall

/-!
# Coverage of the finite index sets

The list of principal minors ranges over injective words, so an index
set may occur in more than one order. The determinant is unchanged
and every subset occurs.
-/

@[expose] public section

namespace HeineShephard.Curvature.Checker

open MvPolynomial MixedVolume.Represented VolumePolynomials

def Has (l : List Poly) (q : Ring) : Prop := ∃ p ∈ l, denote p = q

theorem has_nil (q : Ring) : Has [] q ↔ False := by simp [Has]

theorem has_cons (p : Poly) (l : List Poly) (q : Ring) :
    Has (p :: l) q ↔ denote p = q ∨ Has l q := by
  simp only [Has, List.mem_cons, or_and_right, exists_or, exists_eq_left]

theorem has_append (l m : List Poly) (q : Ring) :
    Has (l ++ m) q ↔ Has l q ∨ Has m q := by
  simp only [Has, List.mem_append, or_and_right, exists_or]

theorem has_flatMap {α : Type} (l : List α) (f : α → List Poly) (q : Ring) :
    Has (l.flatMap f) q ↔ ∃ i ∈ l, Has (f i) q := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp hp
    exact ⟨i, hi, p, h, rfl⟩
  · rintro ⟨i, hi, p, h, rfl⟩
    exact ⟨p, List.mem_flatMap.mpr ⟨i, hi, h⟩, rfl⟩

theorem has_range (n : ℕ) (f : ℕ → List Poly) (q : Ring) :
    Has ((List.range n).flatMap f) q ↔ ∃ i : Fin n, Has (f i.val) q := by
  rw [has_flatMap]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, List.mem_range.mp hi⟩, h⟩,
    fun ⟨i, h⟩ => ⟨i.val, List.mem_range.mpr i.isLt, h⟩⟩

theorem has_modes (d s : ℕ) (f : ℕ × ℕ → List Poly) (q : Ring) :
    Has ((modes d s).flatMap f) q ↔
      ∃ i : ↥((Data.tables d).active s), Has (f i.val.val) q := by
  rw [has_flatMap]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨i, rfl⟩ := mem_modes.mp ha
    exact ⟨i,h⟩
  · rintro ⟨i,h⟩
    exact ⟨_, mem_modes.mpr ⟨i,rfl⟩, h⟩

theorem has_indices (n d : ℕ) (f : Word → Poly) (q : Ring) :
    Has ((Data.indices n d).map f) q ↔ ∃ a : MultiIndex n d, denote (f (Data.multi a)) = q := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    obtain ⟨a, rfl⟩ := Data.mem_indices.mp hw
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, List.mem_map.mpr ⟨_, Data.mem_indices.mpr ⟨a,rfl⟩, rfl⟩, rfl⟩

def minors (d j : ℕ) (p : Poly) : List Poly :=
  (List.range (d + 1)).flatMap fun k => (arrangements d k).map (probeMinor d j p)

@[fun_prop] theorem effective_minors {α : Type} [Representation α]
    {d j : α → ℕ} {p : α → Poly} (hd : Effective d) (hj : Effective j) (hp : Effective p) :
    Effective (fun x => minors (d x) (j x) (p x)) := by unfold minors; fun_prop

theorem has_minors (d j : ℕ) (p : Poly) (q : Ring) :
    Has (minors d j p) q ↔ ∃ S : Finset (Fin d),
      principalMinor (curvatureAt (separate d (denote p)) ((Data.tables d).point Ring j)) S = q := by
  rw [minors, has_flatMap]
  constructor
  · rintro ⟨k, _, t, ht, rfl⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
    obtain ⟨v, hv, rfl⟩ := mem_arrangements.mp hw
    exact ⟨_, (denote_probeMinor j p v hv).symm⟩
  · rintro ⟨S, rfl⟩
    let e := (Fintype.equivFin ↥S).symm
    let v := fun i => (e i).val
    have hv : Function.Injective v := Subtype.val_injective.comp e.injective
    have he : Finset.univ.image v = S := by
      ext i
      constructor
      · intro hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        exact (e j).property
      · intro hi
        obtain ⟨j, hj⟩ := e.surjective ⟨i,hi⟩
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, congrArg Subtype.val hj⟩
    have hc : Fintype.card ↥S ≤ d := by
      simpa using Fintype.card_le_of_injective v hv
    refine ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le hc), _,
      List.mem_map.mpr ⟨_, mem_arrangements.mpr ⟨v,hv,rfl⟩,rfl⟩, ?_⟩
    rw [denote_probeMinor j p v hv, he]

end HeineShephard.Curvature.Checker
