module

public import HeineShephard.Curvature.UniformWords
public import HeineShephard.Curvature.RationalHaar

/-!
# Effective enumeration of the pairing tensors

A matching is represented by the list of its partners. The list filter
tests the two defining identities and hence also guarantees bijectivity.
-/

@[expose] public section

namespace HeineShephard.Curvature.Data

open MixedVolume.Represented TauCeti

variable {m d k : ℕ}

theorem allRange {p : ℕ → Prop} :
    AllMem (List.range m) p ↔ ∀ i : Fin m, p i.val := by
  simp only [AllMem, List.mem_range]
  exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩

def IsMatching (v : Word) : Prop :=
  AllMem (List.range v.length) fun i =>
    (v.getD (v.getD i 0) 0 = i) ∧ ¬(v.getD i 0 = i)

instance instDecidableIsMatching : DecidablePred IsMatching := by
  intro v
  unfold IsMatching
  infer_instance

def matchings (k : ℕ) : List Word := (words (2 * k) (2 * k)).filter fun v => IsMatching v

def partnerList (p : Pairing k) := pack p.val

theorem partnerList_injective : Function.Injective (@partnerList k) := by
  intro p q h
  exact PerfectMatching.ext fun i => congrFun (pack_injective h) i

def Matched (v : Fin m → Fin m) : Prop := (∀ i, v (v i) = i) ∧ ∀ i, v i ≠ i

instance : DecidablePred (@Matched m) := by
  intro v
  unfold Matched
  infer_instance

theorem isMatching_pack (v : Fin m → Fin m) : IsMatching (pack v) ↔ Matched v := by
  simp only [IsMatching, pack_length, allRange, pack_getD, Fin.val_inj,
    forall_and, Matched, ne_eq]

def partnerEquiv (k : ℕ) :
    {v : Fin (2 * k) → Fin (2 * k) // Matched v} ≃ Pairing k where
  toFun v := PerfectMatching.ofInvolutive (f := v.val) v.property.1 v.property.2
  invFun p := ⟨p.val, isPerfectMatching_iff.mp p.property⟩
  left_inv _ := Subtype.ext (funext fun i => PerfectMatching.ofInvolutive_apply _ _ i)
  right_inv _ := PerfectMatching.ext fun i => PerfectMatching.ofInvolutive_apply _ _ i

theorem partnerEquiv_pack (v : {v : Fin (2 * k) → Fin (2 * k) // Matched v}) :
    partnerList (partnerEquiv k v) = pack v.val := by
  apply congrArg pack
  exact funext fun i => PerfectMatching.ofInvolutive_apply _ _ i

theorem mem_matchings {w : Word} : w ∈ matchings k ↔ ∃ p : Pairing k, partnerList p = w := by
  rw [matchings, List.mem_filter, mem_words, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v, rfl⟩, hv⟩
    exact ⟨partnerEquiv k ⟨v, (isMatching_pack v).mp hv⟩, partnerEquiv_pack _⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨p.val, rfl⟩, (isMatching_pack p.val).mpr (isPerfectMatching_iff.mp p.property)⟩

theorem sum_matchings {R : Type} [AddCommMonoid R] (k : ℕ) (f : Word → R) :
    ((matchings k).map f).sum = ∑ p : Pairing k, f (partnerList p) := by
  rw [matchings, sum_words_filter IsMatching Matched isMatching_pack]
  exact Fintype.sum_equiv (partnerEquiv k) _ _ fun v => congrArg f (partnerEquiv_pack v).symm

def delta (v i : Word) : ℚ :=
  if AllMem (List.range v.length) (fun r => i.getD (v.getD r 0) 0 = i.getD r 0) then 1 else 0

theorem delta_eq (p : Pairing k) (i : Fin (2 * k) → Fin d) :
    delta (partnerList p) (pack i) = deltaQ p i := by
  simp only [delta, partnerList, pack_length, allRange, pack_getD, Fin.val_inj, deltaQ]

def gram (d k : ℕ) (v w : Word) : ℚ :=
  ((words (2 * k) d).map fun i => delta v i * delta w i).sum

theorem gram_eq (d : ℕ) (p q : Pairing k) :
    gram d k (partnerList p) (partnerList q) = pairingGramQ d k p q := by
  rw [gram, sum_words, pairingGramQ, Matrix.mul_apply]
  simp only [delta_eq, deltaMatrix, Matrix.transpose_apply, Matrix.of_apply]

variable {α : Type} [Representation α]

@[fun_prop] theorem primitive_isMatching {v : α → Word} (hv : Primitive v) :
    PrimitivePred (fun x => IsMatching (v x)) := by
  unfold IsMatching
  fun_prop

@[fun_prop] theorem primitive_matchings {k : α → ℕ} (hk : Primitive k) :
    Primitive (fun x => matchings (k x)) := by
  unfold matchings
  fun_prop

@[fun_prop] theorem primitive_delta {v i : α → Word} (hv : Primitive v) (hi : Primitive i) :
    Primitive (fun x => delta (v x) (i x)) := by
  unfold delta
  fun_prop

@[fun_prop] theorem primitive_gram {d k : α → ℕ} {v w : α → Word}
    (hd : Primitive d) (hk : Primitive k) (hv : Primitive v) (hw : Primitive w) :
    Primitive (fun x => gram (d x) (k x) (v x) (w x)) := by
  unfold gram
  fun_prop

end HeineShephard.Curvature.Data
