/- Adapted from the earlier Folkerts development for Lean 4.36.0. See docs/Provenance.md. -/
module

public import HeineShephard.Effective.Represented
public import Mathlib.Data.List.Sublists
public import Mathlib.Algebra.BigOperators.Fin
public import mixed_volume.computability.rational_primrec

@[expose] public section
set_option autoImplicit false
open scoped BigOperators

namespace MixedVolume.Represented

def PrimitivePred {α : Type} [Representation α] (p : α → Prop) : Prop :=
  PrimrecPred (fun c : Code α => p (decode c))

namespace PrimitivePred

variable {α β : Type} [Representation α] [Representation β]

theorem of_eq {p q : α → Prop} (hp : PrimitivePred p) (h : ∀ x, p x ↔ q x) :
    PrimitivePred q := _root_.PrimrecPred.of_eq hp (fun c => h (decode c))

theorem comp {p : β → Prop} {f : α → β} (hp : PrimitivePred p) (hf : Primitive f) :
    PrimitivePred (fun x => p (f x)) := by
  obtain ⟨F,hF,he⟩ := hf
  exact _root_.PrimrecPred.of_eq (_root_.PrimrecPred.comp hp hF) (fun c => by rw [he])

theorem not {p : α → Prop} (hp : PrimitivePred p) : PrimitivePred (fun x => ¬p x) :=
  PrimrecPred.not hp

theorem and {p q : α → Prop} (hp : PrimitivePred p) (hq : PrimitivePred q) :
    PrimitivePred (fun x => p x ∧ q x) := PrimrecPred.and hp hq

theorem or {p q : α → Prop} (hp : PrimitivePred p) (hq : PrimitivePred q) :
    PrimitivePred (fun x => p x ∨ q x) := PrimrecPred.or hp hq

theorem nat_le {f g : α → ℕ} (hf : Primitive f) (hg : Primitive g) :
    PrimitivePred (fun x => f x ≤ g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact (Primrec.nat_le.comp hF hG).of_eq (fun c => by
    change Nat.le (F c) (G c) ↔ f (decode c) ≤ g (decode c)
    rw [←heF c,←heG c]; rfl)

theorem nat_lt {f g : α → ℕ} (hf : Primitive f) (hg : Primitive g) :
    PrimitivePred (fun x => f x < g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact (Primrec.nat_lt.comp hF hG).of_eq (fun c => by
    change Nat.lt (F c) (G c) ↔ f (decode c) < g (decode c)
    rw [←heF c,←heG c]; rfl)

theorem rat_nonnegative : PrimitivePred (fun q : ℚ => 0 ≤ q) := by
  apply (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).of_eq
  intro c
  change c.2.1 ≤ c.1 ↔ 0 ≤ RationalCode.eval c
  have hd : 0 < (RationalCode.denominator c : ℚ) := by
    exact_mod_cast RationalCode.denominator_pos c
  rw [RationalCode.eval,le_div_iff₀ hd,zero_mul,sub_nonneg]
  exact_mod_cast (Iff.rfl : c.2.1 ≤ c.1 ↔ c.2.1 ≤ c.1)

theorem le {f g : α → ℚ} (hf : Primitive f) (hg : Primitive g) :
    PrimitivePred (fun x => f x ≤ g x) :=
  (rat_nonnegative.comp (hg.sub hf)).of_eq fun _ => sub_nonneg

theorem lt {f g : α → ℚ} (hf : Primitive f) (hg : Primitive g) :
    PrimitivePred (fun x => f x < g x) :=
  (le hg hf).not.of_eq fun _ => not_le

theorem eq {f g : α → ℚ} (hf : Primitive f) (hg : Primitive g) :
    PrimitivePred (fun x => f x = g x) :=
  ((le hf hg).and (le hg hf)).of_eq fun _ => le_antisymm_iff.symm

theorem forall_mem {p : α × β → Prop} {f : α → List β}
    (hp : PrimitivePred p) (hf : Primitive f) :
    PrimitivePred (fun x => ∀ y ∈ f x, p (x,y)) := by
  obtain ⟨F,hF,heF⟩ := hf
  change PrimrecPred (fun q : Code α × Code β => p (decode q.1,decode q.2)) at hp
  have hs : Primrec (fun q : Code β × Code α => (q.2,q.1)) :=
    Primrec.pair Primrec.snd Primrec.fst
  have hp' : PrimrecPred (fun q : Code β × Code α => p (decode q.2,decode q.1)) :=
    _root_.PrimrecPred.comp
      (p := fun q : Code α × Code β => p (decode q.1,decode q.2))
      (f := fun q : Code β × Code α => (q.2,q.1)) hp hs
  have h := (PrimrecRel.forall_mem_list (R := fun d c => p (decode c,decode d))
    hp').comp
    hF Primrec.id
  apply h.of_eq
  intro c
  change (∀ y, List.Mem y (F c) → p (decode c,decode y)) ↔
    ∀ y ∈ f (decode c), p (decode c,y)
  rw [←heF c]
  change (∀ y, List.Mem y (F c) → p (decode c,decode y)) ↔
    ∀ y ∈ (F c).map decode, p (decode c,y)
  simp; rfl

end PrimitivePred

namespace Primitive

variable {α β γ δ : Type} [Representation α] [Representation β]
  [Representation γ] [Representation δ]

theorem ite {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : PrimitivePred p) (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => if p x then f x else g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  refine ⟨fun c => if p (decode c) then F c else G c,Primrec.ite hp hF hG,?_⟩
  intro c
  by_cases h : p (decode c) <;> simp only [h,ite_true,ite_false,heF,heG]

theorem nat_add {f g : α → ℕ} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f x + g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact ⟨fun c => Nat.add (F c) (G c),Primrec.nat_add.comp hF hG,
    fun c => by
      change Nat.add (F c) (G c) = f (decode c) + g (decode c)
      exact congrArg₂ Nat.add (heF c) (heG c)⟩

theorem nat_sub {f g : α → ℕ} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f x - g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact ⟨fun c => Nat.sub (F c) (G c),Primrec.nat_sub.comp hF hG,
    fun c => by
      change Nat.sub (F c) (G c) = f (decode c) - g (decode c)
      exact congrArg₂ Nat.sub (heF c) (heG c)⟩

theorem nat_mul {f g : α → ℕ} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f x * g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact ⟨fun c => Nat.mul (F c) (G c),Primrec.nat_mul.comp hF hG,
    fun c => by
      change Nat.mul (F c) (G c) = f (decode c) * g (decode c)
      exact congrArg₂ Nat.mul (heF c) (heG c)⟩

theorem list_cons {f : α → β} {g : α → List β} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f x :: g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact ⟨fun c => F c :: G c,Primrec.list_cons.comp hF hG,
    fun c => by
      change decode (F c) :: (G c).map decode = f (decode c) :: g (decode c)
      rw [heF]; exact congrArg _ (heG c)⟩

theorem list_append {f g : α → List β} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f x ++ g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact ⟨fun c => List.append (F c) (G c),Primrec.list_append.comp hF hG,
    fun c => by
      change (List.append (F c) (G c)).map decode =
        f (decode c) ++ g (decode c)
      exact (List.map_append (f := decode) (l₁ := F c) (l₂ := G c)).trans
        (congrArg₂ List.append (heF c) (heG c))⟩

theorem list_length {f : α → List β} (hf : Primitive f) :
    Primitive (fun x => (f x).length) := by
  obtain ⟨F,hF,heF⟩ := hf
  exact ⟨fun c => (F c).length,Primrec.list_length.comp hF,
    fun c => by
      change (F c).length = (f (decode c)).length
      rw [←heF c]; exact (List.length_map _).symm⟩

theorem list_range {f : α → ℕ} (hf : Primitive f) :
    Primitive (fun x => List.range (f x)) := by
  obtain ⟨F,hF,heF⟩ := hf
  exact ⟨fun c => List.range (F c),Primrec.list_range.comp hF,
    fun c => by
      change (List.range (F c)).map _root_.id = List.range (f (decode c))
      have hn : (F c : ℕ) = f (decode c) := heF c
      simpa only [List.map_id] using congrArg List.range hn⟩

theorem list_getD (b : β) {f : α → List β} {g : α → ℕ}
    (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => (f x).getD (g x) b) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  obtain ⟨d,hd⟩ := Representation.onto b
  refine ⟨fun c => (F c).getD (G c) d,(Primrec.list_getD d).comp hF hG,?_⟩
  intro c
  change decode ((F c).getD (G c) d) = (f (decode c)).getD (g (decode c)) b
  rw [←heF c,←heG c,←hd]
  exact (List.getD_map (F c) d decode).symm

theorem list_foldr {f : α → List β} {g : α → γ} {h : α × (β × γ) → γ}
    (hf : Primitive f) (hg : Primitive g) (hh : Primitive h) :
    Primitive (fun x => (f x).foldr (fun b c => h (x,(b,c))) (g x)) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  obtain ⟨H,hH,heH⟩ := hh
  refine ⟨fun c => (F c).foldr (fun b d => H (c,(b,d))) (G c),
    Primrec.list_foldr (h := fun c p => H (c,p)) hF hG (Primrec₂.mk hH),?_⟩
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

theorem list_flatMap {f : α → List β} {g : α × β → List γ}
    (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => (f x).flatMap (fun y => g (x,y))) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  refine ⟨fun c => (F c).flatMap (fun d => G (c,d)),
    Primrec.list_flatMap hF (Primrec₂.mk hG),?_⟩
  intro c
  change ((F c).flatMap (fun d => G (c,d))).map decode =
    (f (decode c)).flatMap (fun y => g (decode c,y))
  rw [List.map_flatMap,←heF c]
  change (F c).flatMap (fun d => (G (c,d)).map decode) =
    ((F c).map decode).flatMap (fun y => g (decode c,y))
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro d hd
  exact heG (c,d)

theorem list_filter {f : α → List β} {p : α × β → Prop} [DecidablePred p]
    (hf : Primitive f) (hp : PrimitivePred p) :
    Primitive (fun x => (f x).filter (fun y => p (x,y))) := by
  obtain ⟨F,hF,heF⟩ := hf
  change PrimrecPred (fun q : Code α × Code β => p (decode q.1,decode q.2)) at hp
  have hs : Primrec (fun q : Code β × Code α => (q.2,q.1)) :=
    Primrec.pair Primrec.snd Primrec.fst
  have hp' : PrimrecPred (fun q : Code β × Code α => p (decode q.2,decode q.1)) :=
    _root_.PrimrecPred.comp
      (p := fun q : Code α × Code β => p (decode q.1,decode q.2))
      (f := fun q : Code β × Code α => (q.2,q.1)) hp hs
  refine ⟨fun c => (F c).filter (fun d => p (decode c,decode d)),
    (PrimrecRel.listFilter (R := fun d c => p (decode c,decode d))
      hp').comp hF Primrec.id,?_⟩
  intro c
  change ((F c).filter (fun d => p (decode c,decode d))).map decode =
    (f (decode c)).filter (fun y => p (decode c,y))
  rw [←heF c]
  change ((F c).filter _).map decode = ((F c).map decode).filter _
  simp only [List.filter_map]; rfl

theorem nat_rec {f : α → ℕ} {g : α → β} {h : α × (ℕ × β) → β}
    (hf : Primitive f) (hg : Primitive g) (hh : Primitive h) :
    Primitive (fun x => Nat.rec (motive := fun _ => β) (g x)
      (fun n z => h (x,(n,z))) (f x)) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  obtain ⟨H,hH,heH⟩ := hh
  refine ⟨fun c => Nat.rec (motive := fun _ => Code β) (G c)
      (fun n z => H (c,(n,z))) (F c),
    Primrec.nat_rec' (h := fun c p => H (c,p)) hF hG (Primrec₂.mk hH),?_⟩
  intro c
  change decode (Nat.rec (motive := fun _ => Code β) (G c)
    (fun n z => H (c,(n,z))) (F c)) =
    Nat.rec (motive := fun _ => β) (g (decode c))
      (fun n z => h (decode c,(n,z))) (f (decode c))
  rw [←heF c]
  change decode (Nat.rec (motive := fun _ => Code β) (G c)
    (fun n z => H (c,(n,z))) (F c)) =
    Nat.rec (motive := fun _ => β) (g (decode c))
      (fun n z => h (decode c,(n,z))) (F c)
  induction F c with
  | zero => exact heG c
  | succ n ih =>
    simp only [heH]
    exact congrArg (fun z => h (decode c,(n,z))) ih

theorem list_take {f : α → List β} {g : α → ℕ}
    (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => (f x).take (g x)) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  refine ⟨fun c => (F c).take (G c),Primrec.list_take.comp hG hF,?_⟩
  intro c
  change ((F c).take (G c)).map decode = (f (decode c)).take (g (decode c))
  rw [←heF c,←heG c]
  change ((F c).take (G c)).map decode = ((F c).map decode).take (G c)
  exact List.map_take

theorem list_ofFn {n : ℕ} {f : α → Fin n → β}
    (hf : ∀ i, Primitive (fun x => f x i)) :
    Primitive (fun x => List.ofFn (f x)) := by
  classical
  choose F hF he using hf
  refine ⟨fun c => List.ofFn (fun i => F i c),Primrec.list_ofFn hF,?_⟩
  intro c
  change (List.ofFn (fun i => F i c)).map decode = List.ofFn (f (decode c))
  rw [List.map_ofFn]
  congr 1
  exact funext fun i => he i c

theorem list_sum {f : α → List ℚ} (hf : Primitive f) :
    Primitive (fun x => (f x).sum) := by
  have h := list_foldr hf (const (0 : ℚ))
    ((fst.comp snd).add (snd.comp snd))
  exact h.of_eq fun _ => rfl

theorem list_prod {f : α → List ℚ} (hf : Primitive f) :
    Primitive (fun x => (f x).prod) := by
  have h := list_foldr hf (const (1 : ℚ))
    ((fst.comp snd).mul (snd.comp snd))
  exact h.of_eq fun _ => rfl

/-- The exponent is an ordinary natural-number input, without a fixed bound. -/
theorem pow_nat {f : α → ℚ} {g : α → ℕ} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f x ^ g x) := by
  have h := nat_rec hg (const (1 : ℚ))
    ((snd.comp snd).mul (hf.comp fst))
  apply h.of_eq
  intro x
  induction g x with
  | zero => simp
  | succ n ih => simp only [pow_succ, ih]

/-- A sum over a data-dependent finite range is primitive recursive. -/
theorem range_sum {f : α × ℕ → ℚ} {n : α → ℕ}
    (hf : Primitive f) (hn : Primitive n) :
    Primitive (fun x => ((List.range (n x)).map (fun i => f (x,i))).sum) :=
  list_sum (list_map (list_range hn) hf)

theorem range_sum_eq_fin_sum (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  have h : (List.range n).map f = List.ofFn (fun i : Fin n => f i) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [h, List.sum_ofFn]

theorem finset_sum {ι : Type} (s : Finset ι) {f : α → ι → ℚ}
    (hf : ∀ i ∈ s, Primitive (fun x => f x i)) :
    Primitive (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (α := α) (0 : ℚ))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self _ _)).add
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem finite_sum {ι : Type} [Fintype ι] {f : α → ι → ℚ}
    (hf : ∀ i, Primitive (fun x => f x i)) :
    Primitive (fun x => ∑ i, f x i) :=
  finset_sum Finset.univ (fun i _ => hf i)

theorem list_sublists {f : α → List β} (hf : Primitive f) :
    Primitive (fun x => (f x).sublists) := by
  have hstep : Primitive (fun x : α × (β × List (List β)) =>
      x.2.2.flatMap (fun l => [l,x.2.1 :: l])) := by
    apply list_flatMap (g := fun p : (α × (β × List (List β))) × List β =>
      [p.2,p.1.2.1 :: p.2]) (snd.comp snd)
    exact list_cons snd
      (list_cons (list_cons (fst.comp (snd.comp fst)) snd) (const []))
  have h := list_foldr hf (const ([[]] : List (List β))) hstep
  apply h.of_eq
  intro x
  induction f x with
  | nil => rfl
  | cons b l ih => simp only [List.foldr_cons,List.sublists_cons,ih,List.bind_eq_flatMap]

end Primitive

end MixedVolume.Represented

end
