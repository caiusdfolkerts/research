module

public import HeineShephard.Curvature.Verify
public import HeineShephard.Curvature.EffectiveTables

/-!
# Uniform operations for constructing the finite inequalities

In the following modules the dimensions and level are input data.
The target is the sparse polynomial language of the rational checker.
-/

@[expose] public section

namespace HeineShephard.Curvature.Checker

open MixedVolume.Represented MvPolynomial

variable {α β γ : Type}

def minus (p q : Poly) := p ++ times (const (-1)) q

def square (p : Poly) := times p p

def total (l : List β) (f : β → Poly) : Poly := l.flatMap f

def product (l : List β) (f : β → Poly) : Poly := (l.map f).foldr times (const 1)

def power (p : Poly) (n : ℕ) : Poly := product (List.range n) fun _ => p

@[simp] theorem denote_minus (p q : Poly) : denote (minus p q) = denote p - denote q := by
  simp [minus, sub_eq_add_neg]

@[simp] theorem denote_square (p : Poly) : denote (square p) = denote p ^ 2 := by
  simp [square, sq]

theorem denote_total (l : List β) (f : β → Poly) :
    denote (total l f) = (l.map fun i => denote (f i)).sum := denote_flatMap _ _

theorem denote_product (l : List β) (f : β → Poly) :
    denote (product l f) = (l.map fun i => denote (f i)).prod := by
  induction l with
  | nil => simp [product]
  | cons x l ih =>
    rw [show product (x :: l) f = times (f x) (product l f) from rfl,
      denote_times, ih, List.map_cons, List.prod_cons]

theorem denote_sum (d : ℕ) (f : ℕ → Poly) :
    denote (total (List.range d) f) = ∑ i : Fin d, denote (f i.val) := by
  rw [denote_total, Uniform.range_sum]

theorem range_product {R : Type} [CommMonoid R] (d : ℕ) (f : ℕ → R) :
    ((List.range d).map f).prod = ∏ i : Fin d, f i.val := by
  rw [MixedVolume.EliminationCorrectness.range_map, List.prod_ofFn]

theorem denote_prod (d : ℕ) (f : ℕ → Poly) :
    denote (product (List.range d) f) = ∏ i : Fin d, denote (f i.val) := by
  rw [denote_product, range_product]

@[simp] theorem denote_power (p : Poly) (n : ℕ) : denote (power p n) = denote p ^ n := by
  simp [power, denote_prod]

section Programs

variable [Representation α] [Representation β] [Representation γ]

@[fun_prop] theorem effective_cons {f : α → β} {g : α → List β}
    (hf : Effective f) (hg : Effective g) :
    Effective (fun x => f x :: g x) :=
  (Primitive.list_cons Primitive.fst Primitive.snd).effective.comp (hf.pair hg)

@[fun_prop] theorem effective_foldr {f : α → List β} {g : α → γ} {h : α → β → γ → γ}
    (hf : Effective f) (hg : Effective g)
    (hh : Effective (fun p : α × (β × γ) => h p.1 p.2.1 p.2.2)) :
    Effective (fun x => (f x).foldr (h x) (g x)) :=
  Effective.list_foldr (h := fun p => h p.1 p.2.1 p.2.2) hf hg hh

@[fun_prop] theorem effective_flatMap {f : α → List β} {g : α → β → List γ}
    (hf : Effective f) (hg : Effective (fun p : α × β => g p.1 p.2)) :
    Effective (fun x => (f x).flatMap (g x)) := by
  have h : Effective (fun x => ((f x).map (g x)).foldr (· ++ ·) []) := by fun_prop
  apply h.of_eq
  intro x
  induction f x with
  | nil => rfl
  | cons y l ih => rw [List.map_cons, List.foldr_cons, ih, List.flatMap_cons]

@[fun_prop] theorem effective_const {f : α → ℚ} (hf : Effective f) :
    Effective (fun x => const (f x)) := (primitive_const Primitive.id).effective.comp hf

@[fun_prop] theorem effective_atom {f : α → ℕ} (hf : Effective f) :
    Effective (fun x => atom (f x)) := (primitive_atom Primitive.id).effective.comp hf

@[fun_prop] theorem effective_times {p q : α → Poly} (hp : Effective p) (hq : Effective q) :
    Effective (fun x => times (p x) (q x)) :=
  (primitive_times Primitive.fst Primitive.snd).effective.comp (hp.pair hq)

@[fun_prop] theorem effective_minus {p q : α → Poly} (hp : Effective p) (hq : Effective q) :
    Effective (fun x => minus (p x) (q x)) := by unfold minus; fun_prop

@[fun_prop] theorem effective_square {p : α → Poly} (hp : Effective p) :
    Effective (fun x => square (p x)) := effective_times hp hp

@[fun_prop] theorem effective_total {l : α → List β} {f : α → β → Poly}
    (hl : Effective l) (hf : Effective (fun p : α × β => f p.1 p.2)) :
    Effective (fun x => total (l x) (f x)) := effective_flatMap hl hf

@[fun_prop] theorem effective_product {l : α → List β} {f : α → β → Poly}
    (hl : Effective l) (hf : Effective (fun p : α × β => f p.1 p.2)) :
    Effective (fun x => product (l x) (f x)) := by unfold product; fun_prop

@[fun_prop] theorem effective_power {p : α → Poly} {n : α → ℕ}
    (hp : Effective p) (hn : Effective n) :
    Effective (fun x => power (p x) (n x)) := by unfold power; fun_prop

end Programs

end HeineShephard.Curvature.Checker
