module

public import HeineShephard.Curvature.DataEncoding
public import HeineShephard.Uniform.EffectiveRules
public import HeineShephard.Uniform.Indices

/-!
# Uniform programs for words and rational arrays

Lists of bounded natural numbers encode both tensor indices and monomial
exponents. The summation lemmas show that no multiplicity is introduced
by the list operations. All dimension parameters are program inputs.
-/

@[expose] public section

namespace HeineShephard.Curvature.Data

open MixedVolume MixedVolume.Represented HeineShephard.Uniform VolumePolynomials

variable {α β : Type} {m n : ℕ}

abbrev Word := List ℕ

def pack (v : Fin m → Fin n) : Word := List.ofFn (fun i => (v i).val)

theorem pack_injective : Function.Injective (@pack m n) := by
  intro v w h
  have he := List.ofFn_injective h
  exact funext fun i => Fin.ext (congrFun he i)

@[simp] theorem pack_length (v : Fin m → Fin n) : (pack v).length = m := by simp [pack]

@[simp] theorem pack_getD (v : Fin m → Fin n) (i : Fin m) :
    (pack v).getD i.val 0 = (v i).val := by
  simp [pack, List.getD_eq_getElem?_getD, i.isLt]

def words (m n : ℕ) := powers m (List.range n)

theorem words_eq (m n : ℕ) :
    words m n = (RationalHulls.selections (fun _ : Fin m => List.finRange n)).map pack := by
  rw [words, ← UniformInterpolation.finRange_values n, powers_pack]
  rfl

theorem mem_words {w : Word} : w ∈ words m n ↔ ∃ v : Fin m → Fin n, pack v = w := by
  rw [words_eq]
  simp [RationalHulls.mem_selections]

theorem sum_words_filter {R : Type} [AddCommMonoid R]
    (p : Word → Prop) [DecidablePred p] (q : (Fin m → Fin n) → Prop) [DecidablePred q]
    (h : ∀ v, p (pack v) ↔ q v) (f : Word → R) :
    (((words m n).filter fun w => p w).map f).sum =
      ∑ v : {v // q v}, f (pack v.val) := by
  let L := fun _ : Fin m => List.finRange n
  let B := (RationalHulls.selections L).filter fun v => decide (p (pack v))
  have hn : B.Nodup := by
    apply List.Nodup.filter
    rw [← GridCorrectness.selections_eq]
    exact GridCorrectness.nodup_selections L (fun _ => List.nodup_finRange _)
  have hb : ∀ v, v ∈ B.toFinset ↔ q v := by
    intro v
    simp [B, RationalHulls.mem_selections, L, h v]
  rw [words_eq, List.filter_map, List.map_map]
  exact (List.sum_toFinset (f ∘ pack) hn).symm.trans (Finset.sum_subtype B.toFinset hb _)

theorem sum_words {R : Type} [AddCommMonoid R] (m n : ℕ) (f : Word → R) :
    ((words m n).map f).sum = ∑ v : Fin m → Fin n, f (pack v) := by
  let L := fun _ : Fin m => List.finRange n
  have hn : (RationalHulls.selections L).Nodup := by
    rw [← GridCorrectness.selections_eq]
    exact GridCorrectness.nodup_selections L (fun _ => List.nodup_finRange _)
  have he : (RationalHulls.selections L).toFinset = Finset.univ := by
    ext
    simp [RationalHulls.mem_selections, L]
  rw [words_eq, List.map_map, ← List.sum_toFinset _ hn, he]
  rfl

def key (v : Word) : ℕ := Encodable.encode v

theorem key_injective : Function.Injective key := Encodable.encode_injective

theorem exists_table [Fintype α] (index : α → ℕ) (hi : Function.Injective index)
    (z : β) (f : α → β) : ∃ T : List β, ∀ i, T.getD (index i) z = f i := by
  let g := Function.extend index f (fun _ => z)
  let n := Finset.univ.sup index
  refine ⟨(List.range (n + 1)).map g, fun i => ?_⟩
  have h : index i < n + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := index) (Finset.mem_univ i))
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h,
    Option.map_some, Option.getD_some]
  exact hi.extend_apply f _ i

theorem primitive_key : Primitive key := by
  refine ⟨Encodable.encode, Primrec.encode, fun c => ?_⟩
  change Encodable.encode (α := List ℕ) c = Encodable.encode (c.map id)
  simp

section Programs

variable [Representation α]

@[fun_prop] theorem primitive_key_comp {v : α → Word} (hv : Primitive v) :
    Primitive (fun x => key (v x)) := primitive_key.comp hv

@[fun_prop] theorem primitive_words {m n : α → ℕ} (hm : Primitive m) (hn : Primitive n) :
    Primitive (fun x => words (m x) (n x)) := by
  unfold words
  fun_prop

@[fun_prop] theorem primitive_enumerate_list [Representation β] {n : α → ℕ} (hn : Primitive n) :
    Primitive (fun x => enumerate (List β) (n x)) := (primitive_enumerate _).comp hn

end Programs

end HeineShephard.Curvature.Data
