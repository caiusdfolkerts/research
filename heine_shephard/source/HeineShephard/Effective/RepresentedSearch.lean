/- Adapted from the earlier Folkerts development for Lean 4.36.0. See docs/Provenance.md. -/
module

public import HeineShephard.Effective.RepresentedLists

/-! Total unbounded search and list traversal for represented computation.
Termination is proved mathematically and converted to the standard partial
recursive search theorem; it is never postulated as an oracle.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators

namespace MixedVolume.Represented

theorem computable_list_map {α β γ : Type} [Primcodable α] [Primcodable β]
    [Primcodable γ] {f : α → List β} {g : α → β → γ}
    (hf : Computable f) (hg : Computable₂ g) :
    Computable (fun x => (f x).map (g x)) := by
  let step (x : α) (p : ℕ × List γ) : List γ :=
    match (f x)[p.1]? with
    | none => p.2
    | some b => p.2 ++ [g x b]
  have hs : Computable₂ step := by
    have hc : Computable (fun p : α × (ℕ × List γ) =>
      Option.casesOn (motive := fun _ => List γ) (f p.1)[p.2.1]? p.2.2
        (fun b => p.2.2 ++ [g p.1 b])) := by
      apply Computable.option_casesOn (g := fun p b => p.2.2 ++ [g p.1 b])
        (Computable.list_getElem?.comp (hf.comp Computable.fst)
          (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd)
      exact (Computable.list_concat.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (hg.comp (Computable.fst.comp Computable.fst) Computable.snd)).to₂
    apply Computable₂.mk
    exact hc.of_eq fun p => by
      cases he : (f p.1)[p.2.1]? <;> simp [step,he]
  have hrec := Computable.nat_rec (Computable.list_length.comp hf)
    (Computable.const ([] : List γ)) hs
  have hcorrect (x : α) (k : ℕ) :
      k.rec ([] : List γ) (fun j z => step x (j,z)) = ((f x).take k).map (g x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      change step x (k,Nat.rec ([] : List γ) (fun j z => step x (j,z)) k) = _
      rw [ih,List.take_add_one,List.map_append]
      cases h : (f x)[k]? <;> simp [step,h]
  exact hrec.of_eq fun x => by simpa using hcorrect x (f x).length

theorem computable_list_foldl {α β γ : Type} [Primcodable α] [Primcodable β]
    [Primcodable γ] {f : α → List β} {g : α → γ} {h : α → γ × β → γ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable (fun x => (f x).foldl (fun z b => h x (z,b)) (g x)) := by
  let step (x : α) (p : ℕ × γ) : γ :=
    match (f x)[p.1]? with
    | none => p.2
    | some b => h x (p.2,b)
  have hs : Computable₂ step := by
    have hc : Computable (fun p : α × (ℕ × γ) =>
      Option.casesOn (motive := fun _ => γ) (f p.1)[p.2.1]? p.2.2
        (fun b => h p.1 (p.2.2,b))) := by
      apply Computable.option_casesOn (g := fun p b => h p.1 (p.2.2,b))
        (Computable.list_getElem?.comp (hf.comp Computable.fst)
          (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd)
      exact (hh.comp (Computable.fst.comp Computable.fst)
        ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair
          Computable.snd)).to₂
    apply Computable₂.mk
    exact hc.of_eq fun p => by
      cases he : (f p.1)[p.2.1]? <;> simp [step,he]
  have hrec := Computable.nat_rec (Computable.list_length.comp hf) hg hs
  have hcorrect (x : α) (k : ℕ) :
      k.rec (g x) (fun j z => step x (j,z)) =
        ((f x).take k).foldl (fun z b => h x (z,b)) (g x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      change step x (k,Nat.rec (g x) (fun j z => step x (j,z)) k) = _
      rw [ih,List.take_add_one,List.foldl_append]
      cases hget : (f x)[k]? <;> simp [step,hget]
  exact hrec.of_eq fun x => by simpa using hcorrect x (f x).length

theorem computable_list_foldr {α β γ : Type} [Primcodable α] [Primcodable β]
    [Primcodable γ] {f : α → List β} {g : α → γ} {h : α → β × γ → γ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable (fun x => (f x).foldr (fun b z => h x (b,z)) (g x)) := by
  have hh' : Computable₂ (fun x (p : γ × β) => h x (p.2,p.1)) :=
    (hh.comp Computable.fst
      ((Computable.snd.comp Computable.snd).pair
        (Computable.fst.comp Computable.snd))).to₂
  exact (computable_list_foldl (Computable.list_reverse.comp hf) hg hh').of_eq
    fun x => by simp only [List.foldl_reverse]

def EffectivePred {α : Type} [Representation α] (p : α → Prop) : Prop :=
  ComputablePred (fun c : Code α => p (decode c))

namespace Effective
variable {α β γ : Type} [Representation α] [Representation β] [Representation γ]

theorem of_eq {f g : α → β} (hf : Effective f) (h : ∀ x, f x=g x) : Effective g := by
  obtain ⟨F,hF,he⟩ := hf
  exact ⟨F,hF,fun c => (he c).trans (h _)⟩

theorem comp {f : β → γ} {g : α → β} (hf : Effective f) (hg : Effective g) :
    Effective (fun x => f (g x)) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact ⟨F ∘ G,hF.comp hG,fun c => by rw [Function.comp_apply,heF,heG]⟩

theorem id : Effective (_root_.id : α → α) := Primitive.id.effective
theorem const (b : β) : Effective (fun _ : α => b) := (Primitive.const b).effective
theorem fst : Effective (Prod.fst : α × β → α) := Primitive.fst.effective
theorem snd : Effective (Prod.snd : α × β → β) := Primitive.snd.effective

theorem pair {f : α → β} {g : α → γ} (hf : Effective f) (hg : Effective g) :
    Effective (fun x => (f x,g x)) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact ⟨fun c => (F c,G c),Computable.pair hF hG,fun c => Prod.ext (heF c) (heG c)⟩

theorem add {f g : α → ℚ} (hf : Effective f) (hg : Effective g) :
    Effective (fun x => f x+g x) :=
  (Primitive.add Primitive.fst Primitive.snd).effective.comp (hf.pair hg)

theorem mul {f g : α → ℚ} (hf : Effective f) (hg : Effective g) :
    Effective (fun x => f x*g x) :=
  (Primitive.mul Primitive.fst Primitive.snd).effective.comp (hf.pair hg)

theorem sub {f g : α → ℚ} (hf : Effective f) (hg : Effective g) :
    Effective (fun x => f x-g x) :=
  (Primitive.sub Primitive.fst Primitive.snd).effective.comp (hf.pair hg)

theorem div {f g : α → ℚ} (hf : Effective f) (hg : Effective g) :
    Effective (fun x => f x/g x) :=
  (Primitive.div Primitive.fst Primitive.snd).effective.comp (hf.pair hg)

theorem nat {f : α → ℕ} (hf : Effective f) : Effective (fun x => (f x : ℚ)) :=
  (Primitive.nat Primitive.id).effective.comp hf

theorem fin_function {n : ℕ} {f : α → Fin n → β}
    (hf : ∀ i, Effective (fun x => f x i)) : Effective f := by
  classical
  choose F hF he using hf
  refine ⟨fun c i => F i c,?_,fun c => funext (fun i => he i c)⟩
  exact (Primrec.vector_get'.to_comp.comp (Computable.vector_ofFn hF)).of_eq
    fun _ => by funext i; simp

theorem list_map {f : α → List β} {g : α × β → γ}
    (hf : Effective f) (hg : Effective g) :
    Effective (fun x => (f x).map (fun y => g (x,y))) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  refine ⟨fun c => (F c).map (fun d => G (c,d)),computable_list_map hF hG.to₂,?_⟩
  intro c
  change ((F c).map (fun d => G (c,d))).map decode =
    (f (decode c)).map (fun y => g (decode c,y))
  rw [List.map_map,←heF c]
  change (F c).map _ = ((F c).map decode).map _
  rw [List.map_map]
  congr 1
  exact funext fun d => heG (c,d)

theorem list_length {f : α → List β} (hf : Effective f) :
    Effective (fun x => (f x).length) :=
  (Primitive.list_length Primitive.id).effective.comp hf

theorem list_range {f : α → ℕ} (hf : Effective f) :
    Effective (fun x => List.range (f x)) :=
  (Primitive.list_range Primitive.id).effective.comp hf

theorem list_getD (b : β) {f : α → List β} {g : α → ℕ}
    (hf : Effective f) (hg : Effective g) :
    Effective (fun x => (f x).getD (g x) b) :=
  (Primitive.list_getD b Primitive.fst Primitive.snd).effective.comp (hf.pair hg)

theorem list_sum {f : α → List ℚ} (hf : Effective f) :
    Effective (fun x => (f x).sum) :=
  (Primitive.list_sum Primitive.id).effective.comp hf

theorem list_prod {f : α → List ℚ} (hf : Effective f) :
    Effective (fun x => (f x).prod) :=
  (Primitive.list_prod Primitive.id).effective.comp hf

theorem pow_nat {f : α → ℚ} {g : α → ℕ} (hf : Effective f) (hg : Effective g) :
    Effective (fun x => f x ^ g x) :=
  (Primitive.pow_nat Primitive.fst Primitive.snd).effective.comp (hf.pair hg)

theorem range_sum {f : α × ℕ → ℚ} {n : α → ℕ}
    (hf : Effective f) (hn : Effective n) :
    Effective (fun x => ((List.range (n x)).map (fun i => f (x,i))).sum) :=
  list_sum (list_map (list_range hn) hf)

theorem list_foldr {f : α → List β} {g : α → γ} {h : α × (β × γ) → γ}
    (hf : Effective f) (hg : Effective g) (hh : Effective h) :
    Effective (fun x => (f x).foldr (fun b c => h (x,(b,c))) (g x)) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  obtain ⟨H,hH,heH⟩ := hh
  refine ⟨fun c => (F c).foldr (fun b d => H (c,(b,d))) (G c),
    computable_list_foldr (h := fun c p => H (c,p)) hF hG hH.to₂,?_⟩
  intro c
  change decode ((F c).foldr (fun b d => H (c,(b,d))) (G c)) =
    (f (decode c)).foldr (fun b d => h (decode c,(b,d))) (g (decode c))
  rw [←heF c,←heG c]
  change decode ((F c).foldr _ (G c)) = ((F c).map decode).foldr _ (decode (G c))
  generalize F c = l
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldr_cons,List.map_cons,heH]
    exact congrArg (fun z => h (decode c,(decode b,z))) ih

theorem finite_sum {ι : Type} [Fintype ι] {f : α → ι → ℚ}
    (hf : ∀ i, Effective (fun x => f x i)) :
    Effective (fun x => ∑ i, f x i) := by
  classical
  have h (s : Finset ι) : Effective (fun x => ∑ i ∈ s, f x i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (const (α := α) (0 : ℚ))
    | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih
  exact h Finset.univ

end Effective

theorem PrimitivePred.effective {α : Type} [Representation α] {p : α → Prop}
    (hp : PrimitivePred p) : EffectivePred p := hp.computablePred

namespace EffectivePred
variable {α β : Type} [Representation α] [Representation β]

theorem of_eq {p q : α → Prop} (hp : EffectivePred p) (h : ∀ x, p x ↔ q x) :
    EffectivePred q := _root_.ComputablePred.of_eq hp (fun c => h (decode c))

theorem comp {p : β → Prop} {f : α → β} (hp : EffectivePred p) (hf : Effective f) :
    EffectivePred (fun x => p (f x)) := by
  classical
  obtain ⟨F,hF,he⟩ := hf
  exact _root_.ComputablePred.of_eq ((hp.decide.comp hF).computablePred) (fun c => by rw [he])

theorem not {p : α → Prop} (hp : EffectivePred p) : EffectivePred (fun x => ¬p x) :=
  ComputablePred.not hp

theorem and {p q : α → Prop} (hp : EffectivePred p) (hq : EffectivePred q) :
    EffectivePred (fun x => p x ∧ q x) := by
  classical
  exact ((Primrec.and.to_comp.comp hp.decide hq.decide).of_eq
    (fun _ => by simp)).computablePred

theorem or {p q : α → Prop} (hp : EffectivePred p) (hq : EffectivePred q) :
    EffectivePred (fun x => p x ∨ q x) := by
  classical
  exact ((Primrec.or.to_comp.comp hp.decide hq.decide).of_eq
    (fun _ => by simp)).computablePred

theorem le {f g : α → ℚ} (hf : Effective f) (hg : Effective g) :
    EffectivePred (fun x => f x ≤ g x) :=
  (PrimitivePred.le Primitive.fst Primitive.snd).effective.comp (hf.pair hg)

theorem lt {f g : α → ℚ} (hf : Effective f) (hg : Effective g) :
    EffectivePred (fun x => f x < g x) :=
  (PrimitivePred.lt Primitive.fst Primitive.snd).effective.comp (hf.pair hg)

theorem forall_mem {p : α × β → Prop} {f : α → List β}
    (hp : PrimitivePred p) (hf : Effective f) :
    EffectivePred (fun x => ∀ y ∈ f x, p (x,y)) := by
  have h : PrimitivePred (fun x : α × List β => ∀ y ∈ x.2, p (x.1,y)) :=
    PrimitivePred.forall_mem
      (hp.comp ((Primitive.fst.comp Primitive.fst).pair Primitive.snd)) Primitive.snd
  exact h.effective.comp (Effective.id.pair hf)

end EffectivePred

namespace Effective

theorem find {α : Type} [Representation α] {P : α × ℕ → Prop} [DecidablePred P]
    (hp : EffectivePred P) (he : ∀ x, ∃ k, P (x,k)) :
    Effective (fun x => Nat.find (he x)) := by
  change ComputablePred (fun p : Code α × ℕ => P (decode p.1,p.2)) at hp
  refine ⟨fun c => Nat.find (he (decode c)),?_,fun _ => rfl⟩
  exact Computable.find (P := fun c n => P (decode c,n)) hp (fun c => he (decode c))


end Effective

theorem effective_exists_re {α β : Type} [Representation α] [Representation β]
    {P : α × β → Prop} (hp : EffectivePred P) :
    REPred (fun c : Code α => ∃ b : β, P (decode c,b)) := by
  classical
  let test (c : Code α) (n : ℕ) : Bool :=
    match Encodable.decode (α := Code β) n with
    | none => false
    | some d => decide (P (decode c,decode d))
  have ht : Computable₂ test := by
    have hc : Computable (fun p : Code α × ℕ =>
      Option.casesOn (motive := fun _ => Bool) (Encodable.decode (α := Code β) p.2) false
        (fun d => decide (P (decode p.1,decode d)))) := by
      apply Computable.option_casesOn
        (g := fun p d => decide (P (decode p.1,decode d)))
        (Computable.decode.comp Computable.snd) (Computable.const false)
      exact (hp.decide.comp (Computable.pair (Computable.fst.comp Computable.fst)
        Computable.snd)).to₂
    apply Computable₂.mk
    exact hc.of_eq fun p => by
      cases he : Encodable.decode (α := Code β) p.2 <;> simp [test,he]
  have hs : Partrec (fun c => Nat.rfind (fun n => Part.some (test c n))) :=
    Partrec.rfind ht.partrec₂
  apply hs.dom_re.of_eq
  intro c
  refine Nat.rfind_dom.trans ?_
  simp only [Part.mem_some_iff,Part.some_dom,implies_true,and_true]
  constructor
  · rintro ⟨n,hn⟩
    cases hd : Encodable.decode (α := Code β) n with
    | none => simp [test,hd] at hn
    | some d => exact ⟨decode d,by simpa [test,hd] using hn⟩
  · rintro ⟨b,hb⟩
    obtain ⟨d,hd⟩ := Representation.onto b
    exact ⟨Encodable.encode d,by simp [test,Encodable.encodek,hd,hb]⟩

end MixedVolume.Represented

end
