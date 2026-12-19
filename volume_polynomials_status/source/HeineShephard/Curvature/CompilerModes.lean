module

public import HeineShephard.Curvature.CompilerOps

/-!
# Finite variable names and harmonic indices

A leading tag distinguishes ordinary coefficients from moments. Each
index is a finite word and the standard natural code is injective. The
list of modes is exact, with no repetition and no degree-one terms.
-/

@[expose] public section

namespace HeineShephard.Curvature.Checker

open MixedVolume.Represented VolumePolynomials MvPolynomial

variable {d k n s : ℕ}

def coeffName (a : Word) := Data.key (0 :: a)

def momentName (i : ℕ) (a : ℕ × ℕ) := Data.key [1, i, a.1, a.2]

def modes (d k : ℕ) : List (ℕ × ℕ) :=
  ((List.range (k + 1)).filter fun l => ¬l = 1).flatMap fun l =>
    (List.range (Data.count d l)).map fun b => (l,b)

theorem modes_nodup (d k : ℕ) : (modes d k).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro l _
    exact List.nodup_range.map (fun _ _ h => congrArg Prod.snd h)
  · apply (List.nodup_range.filter _).imp
    intro l m h a hl hm
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
    obtain ⟨_, _, he⟩ := List.mem_map.mp hm
    exact h (congrArg Prod.fst he.symm)

theorem mem_modes {a : ℕ × ℕ} :
    a ∈ modes d k ↔ ∃ i : ↥((Data.tables d).active k), i.val.val = a := by
  rcases a with ⟨l,b⟩
  simp only [modes, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
    List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨l', ⟨hl, h₁⟩, b', hb, rfl, rfl⟩
    exact ⟨⟨⟨⟨l',b'⟩, h₁, hb⟩, (Data.tables d).mem_active.mpr (Nat.le_of_lt_succ hl)⟩, rfl⟩
  · rintro ⟨⟨⟨⟨l',b'⟩, h₁, hb⟩, hl⟩, he⟩
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj (show (l',b') = (l,b) from he)
    exact ⟨l', ⟨Nat.lt_succ_of_le ((Data.tables d).mem_active.mp hl), h₁⟩, b', hb, he₁, he₂⟩

theorem sum_modes {R : Type} [AddCommMonoid R] (d k : ℕ) (f : ℕ × ℕ → R) :
    ((modes d k).map f).sum =
      ∑ a ∈ (Data.tables d).active k, f a.val := by
  rw [← List.sum_toFinset _ (modes_nodup d k)]
  symm
  refine Finset.sum_bij (fun a _ => a.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    (fun _ _ => rfl)
  · intro a ha
    exact List.mem_toFinset.mpr (mem_modes.mpr ⟨⟨a, ha⟩, rfl⟩)
  · intro a ha
    obtain ⟨i, rfl⟩ := mem_modes.mp (List.mem_toFinset.mp ha)
    exact ⟨i.val, i.prop, rfl⟩

theorem sum_modes_subtype {R : Type} [AddCommMonoid R] (d k : ℕ) (f : ℕ × ℕ → R) :
    ((modes d k).map f).sum =
      ∑ a : ↥((Data.tables d).active k), f a.val.val := by
  rw [sum_modes]
  exact (Finset.sum_attach ((Data.tables d).active k) (fun a => f a.val)).symm

def cLabel (a : MultiIndex n d) : ℕ := coeffName (Data.multi a)

def label (d n s : ℕ) : (Data.tables d).Var n s → ℕ
  | .inl a => cLabel a
  | .inr (i,a) => momentName i.val a.val.val

theorem cLabel_injective : Function.Injective (@cLabel n d) := by
  intro a b h
  exact Subtype.ext (Data.pack_injective (List.cons.inj (Data.key_injective h)).2)

theorem label_injective (d n s : ℕ) : Function.Injective (label d n s) := by
  rintro (a | ⟨i,a⟩) (b | ⟨j,b⟩) h
  · exact congrArg Sum.inl (cLabel_injective h)
  · simp [label, cLabel, coeffName, momentName, Data.key_injective.eq_iff] at h
  · simp [label, cLabel, coeffName, momentName, Data.key_injective.eq_iff] at h
  · simp only [label, momentName, Data.key_injective.eq_iff, List.cons.injEq, Fin.val_inj,
      and_true, true_and] at h
    exact congrArg Sum.inr (Prod.ext h.1 (Subtype.ext (Subtype.ext (Prod.ext h.2.1 h.2.2))))

section Programs

variable {α : Type} [Representation α]

@[fun_prop] theorem primitive_modes {d k : α → ℕ} (hd : Primitive d) (hk : Primitive k) :
    Primitive (fun x => modes (d x) (k x)) := by unfold modes; fun_prop

@[fun_prop] theorem effective_modes {d k : α → ℕ} (hd : Effective d) (hk : Effective k) :
    Effective (fun x => modes (d x) (k x)) :=
  (primitive_modes Primitive.fst Primitive.snd).effective.comp (hd.pair hk)

@[fun_prop] theorem effective_key {w : α → Word} (hw : Effective w) :
    Effective (fun x => Data.key (w x)) := Data.primitive_key.effective.comp hw

@[fun_prop] theorem effective_coeffName {w : α → Word} (hw : Effective w) :
    Effective (fun x => coeffName (w x)) := by unfold coeffName; fun_prop

@[fun_prop] theorem effective_momentName {i : α → ℕ} {a : α → ℕ × ℕ}
    (hi : Effective i) (ha : Effective a) :
    Effective (fun x => momentName (i x) (a x)) := by unfold momentName; fun_prop

end Programs

end HeineShephard.Curvature.Checker
