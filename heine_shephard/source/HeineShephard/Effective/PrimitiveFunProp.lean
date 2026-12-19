/- Adapted from the earlier Folkerts development for Lean 4.36.0. See docs/Provenance.md. -/
module

public import HeineShephard.Effective.RepresentedSearch
public import Mathlib.Tactic.FunProp

/-! Ordinary proof-producing automation for represented rational programs.
The registered closure rules all exhibit actual primitive-recursive programs.
The tactic is only an elaborator: its output is checked by the Lean kernel. -/

@[expose] public section
set_option autoImplicit false

namespace MixedVolume.Represented

/-- A named bounded quantifier, so the standard function-property tactic can
recognize its checked closure rule without treating a binder as a function. -/
def AllMem {β : Type} (l : List β) (p : β → Prop) : Prop := ∀ y ∈ l, p y

instance {β : Type} (l : List β) (p : β → Prop) [DecidablePred p] :
    Decidable (AllMem l p) := inferInstanceAs (Decidable (∀ y ∈ l, p y))

namespace Primitive

variable {α : Type} [Representation α]

theorem nat_div {f g : α → ℕ} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f x / g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact ⟨fun c => Nat.div (F c) (G c),Primrec.nat_div.comp hF hG,
    fun c => by
      change Nat.div (F c) (G c) = f (decode c) / g (decode c)
      rw [←heF c,←heG c]; rfl⟩

theorem nat_mod {f g : α → ℕ} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f x % g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact ⟨fun c => Nat.mod (F c) (G c),Primrec.nat_mod.comp hF hG,
    fun c => by
      change Nat.mod (F c) (G c) = f (decode c) % g (decode c)
      rw [←heF c,←heG c]; rfl⟩

theorem nat_pow {f g : α → ℕ} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f x ^ g x) := by
  have h := nat_rec hg (const (1 : ℕ))
    ((snd.comp snd).nat_mul (hf.comp fst))
  refine h.of_eq (fun x => ?_)
  induction g x with
  | zero => rfl
  | succ n ih =>
      simpa only [Nat.rec_add_one,pow_succ] using congrArg (fun z => z * f x) ih

theorem list_foldl {β γ : Type} [Representation β] [Representation γ]
    {f : α → List β} {g : α → γ} {h : α × (γ × β) → γ}
    (hf : Primitive f) (hg : Primitive g) (hh : Primitive h) :
    Primitive (fun x => (f x).foldl (fun c b => h (x,(c,b))) (g x)) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  obtain ⟨H,hH,heH⟩ := hh
  refine ⟨fun c => (F c).foldl (fun d b => H (c,(d,b))) (G c),
    Primrec.list_foldl (h := fun c p => H (c,p)) hF hG (Primrec₂.mk hH),?_⟩
  intro c
  have aux (l : List (Code β)) (z : Code γ) :
      decode (l.foldl (fun d b => H (c,(d,b))) z) =
        (l.map decode).foldl (fun d b => h (decode c,(d,b))) (decode z) := by
    induction l generalizing z with
    | nil => rfl
    | cons b l ih =>
      simp only [List.foldl_cons,List.map_cons,ih,heH]; rfl
  change decode ((F c).foldl (fun d b => H (c,(d,b))) (G c)) =
    (f (decode c)).foldl (fun d b => h (decode c,(d,b))) (g (decode c))
  rw [←heF c,←heG c]
  exact aux (F c) (G c)

/- The curried facades present callback metavariables in higher-order pattern
form to the ordinary elaborator. Their proofs are the exact tuple-code rules
above; no function-space representation is introduced. -/

theorem list_map_curried {β γ : Type} [Representation β] [Representation γ]
    {f : α → List β} {g : α → β → γ}
    (hf : Primitive f) (hg : Primitive (fun p : α × β => g p.1 p.2)) :
    Primitive (fun x => (f x).map (g x)) :=
  list_map (g := fun p => g p.1 p.2) hf hg

theorem list_flatMap_curried {β γ : Type} [Representation β] [Representation γ]
    {f : α → List β} {g : α → β → List γ}
    (hf : Primitive f) (hg : Primitive (fun p : α × β => g p.1 p.2)) :
    Primitive (fun x => (f x).flatMap (g x)) :=
  list_flatMap (g := fun p => g p.1 p.2) hf hg

theorem list_filter_curried {β : Type} [Representation β]
    {f : α → List β} {p : α → β → Prop} [∀ x, DecidablePred (p x)]
    (hf : Primitive f) (hp : PrimitivePred (fun q : α × β => p q.1 q.2)) :
    Primitive (fun x => (f x).filter (fun y => p x y)) :=
  list_filter (p := fun q => p q.1 q.2) hf hp

theorem list_foldr_curried {β γ : Type} [Representation β] [Representation γ]
    {f : α → List β} {g : α → γ} {h : α → β → γ → γ}
    (hf : Primitive f) (hg : Primitive g)
    (hh : Primitive (fun p : α × (β × γ) => h p.1 p.2.1 p.2.2)) :
    Primitive (fun x => (f x).foldr (h x) (g x)) :=
  list_foldr (h := fun p => h p.1 p.2.1 p.2.2) hf hg hh

theorem list_foldl_curried {β γ : Type} [Representation β] [Representation γ]
    {f : α → List β} {g : α → γ} {h : α → γ → β → γ}
    (hf : Primitive f) (hg : Primitive g)
    (hh : Primitive (fun p : α × (γ × β) => h p.1 p.2.1 p.2.2)) :
    Primitive (fun x => (f x).foldl (h x) (g x)) :=
  list_foldl (h := fun p => h p.1 p.2.1 p.2.2) hf hg hh

end Primitive

namespace PrimitivePred

variable {α : Type} [Representation α]

theorem const (p : Prop) : PrimitivePred (fun _ : α => p) := by
  classical
  exact (Primrec.const (α := Code α) (decide p)).primrecPred

theorem nat_eq {f g : α → ℕ} (hf : Primitive f) (hg : Primitive g) :
    PrimitivePred (fun x => f x = g x) :=
  ((nat_le hf hg).and (nat_le hg hf)).of_eq fun _ => le_antisymm_iff.symm

theorem allMem {β : Type} [Representation β] {p : α × β → Prop}
    {f : α → List β} (hp : PrimitivePred p) (hf : Primitive f) :
    PrimitivePred (fun x => AllMem (f x) (fun y => p (x,y))) :=
  forall_mem hp hf

theorem allMem_curried {β : Type} [Representation β] {p : α → β → Prop}
    {f : α → List β} (hp : PrimitivePred (fun q : α × β => p q.1 q.2))
    (hf : Primitive f) : PrimitivePred (fun x => AllMem (f x) (p x)) :=
  forall_mem (p := fun q => p q.1 q.2) hp hf

end PrimitivePred

attribute [fun_prop] Primitive PrimitivePred
attribute [fun_prop] Primitive.id Primitive.const Primitive.fst Primitive.snd
  Primitive.comp Primitive.pair Primitive.nat Primitive.add Primitive.mul
  Primitive.neg Primitive.inv Primitive.abs Primitive.sub Primitive.div
  Primitive.pow_nat Primitive.nat_add Primitive.nat_sub Primitive.nat_mul
  Primitive.nat_div Primitive.nat_mod Primitive.nat_pow
  Primitive.ite Primitive.list_cons Primitive.list_append Primitive.list_length
  Primitive.list_range Primitive.list_getD Primitive.list_map_curried
  Primitive.list_foldr_curried Primitive.list_foldl_curried
  Primitive.list_flatMap_curried Primitive.list_filter_curried Primitive.list_sum Primitive.list_prod
attribute [fun_prop] PrimitivePred.const PrimitivePred.comp PrimitivePred.not
  PrimitivePred.and PrimitivePred.or
  PrimitivePred.nat_le PrimitivePred.nat_lt PrimitivePred.nat_eq
  PrimitivePred.le PrimitivePred.lt PrimitivePred.eq PrimitivePred.allMem_curried

end MixedVolume.Represented

end -- public section
