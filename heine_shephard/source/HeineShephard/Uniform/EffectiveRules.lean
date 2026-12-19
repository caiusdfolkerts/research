module

public import HeineShephard.Uniform.Lists

/-! # Closure of total represented computations under finite tests

A test at one grid level may itself use terminating unbounded search.
The traversal theorem below accommodates this by computing a finite list
of Booleans and then testing whether every entry is true.
-/

@[expose] public section

namespace HeineShephard.Uniform

open MixedVolume.Represented

variable {α β γ : Type} [Representation α] [Representation β] [Representation γ]

theorem effective_map {f : α → List β} {g : α → β → γ}
    (hf : Effective f) (hg : Effective (fun p : α × β => g p.1 p.2)) :
    Effective (fun x => (f x).map (g x)) :=
  Effective.list_map (g := fun p => g p.1 p.2) hf hg

theorem effective_allMem {f : α → List β} {p : α → β → Prop}
    (hf : Effective f) (hp : EffectivePred (fun q : α × β => p q.1 q.2)) :
    EffectivePred (fun x => AllMem (f x) (p x)) := by
  classical
  obtain ⟨F, hF, heF⟩ := hf
  change ComputablePred (fun q : Code α × Code β => p (decode q.1) (decode q.2)) at hp
  have h := computable_list_map (g := fun c d => decide (p (decode c) (decode d))) hF hp.decide.to₂
  have hb : PrimrecPred (fun b : Bool => b = true) := Primrec.id.primrecPred
  apply ComputablePred.of_eq ((hb.forall_mem_list.decide.to_comp.comp h).computablePred)
  intro c
  change (∀ b ∈ (F c).map (fun d => decide (p (decode c) (decode d))), b = true) ↔
    ∀ y ∈ f (decode c), p (decode c) y
  rw [← heF c]
  change _ ↔ ∀ y ∈ (F c).map decode, p (decode c) y
  simp

theorem effective_abs {f : α → ℚ} (hf : Effective f) :
    Effective (fun x => |f x|) := Primitive.id.abs.effective.comp hf

attribute [fun_prop] Effective EffectivePred
attribute [fun_prop] Effective.id Effective.const Effective.fst Effective.snd Effective.comp
  Effective.pair Effective.add Effective.mul Effective.sub Effective.div Effective.pow_nat
  Effective.nat Effective.list_range Effective.list_getD Effective.list_sum Effective.list_length
  effective_map effective_abs
attribute [fun_prop] EffectivePred.comp EffectivePred.lt EffectivePred.le EffectivePred.and
  EffectivePred.or EffectivePred.not effective_allMem

end HeineShephard.Uniform
