module

public import HeineShephard.Curvature.Sparse
public import HeineShephard.Certificates.Basic

/-!
# Direct verification of rational curvature certificates

A witness consists of a rational margin and lists of polynomials to
square. The same primitive-recursive checker works for all finite lists
of generators. The test is equivalent to the exact polynomial identity
in (4.9).
-/

@[expose] public section

namespace HeineShephard.Curvature.Checker

open MixedVolume.Represented MvPolynomial Certificates

abbrev Witness := ℚ × List Poly × List (List Poly)

def squares (a : List Poly) : Poly := a.flatMap fun p => times p p

def weighted (g : List Poly) (b : List (List Poly)) : Poly :=
  (List.range g.length).flatMap fun i => times (squares (b.getD i [])) (g.getD i [])

def Accept (g : List Poly) (p : Poly) (w : Witness) : Prop :=
  0 < w.1 ∧ Equal (p ++ const (-w.1)) (squares w.2.1 ++ weighted g w.2.2)

instance (g : List Poly) (p : Poly) (w : Witness) : Decidable (Accept g p w) := by
  unfold Accept
  infer_instance

def verify (g : List Poly) (p : Poly) (w : Witness) : Bool := decide (Accept g p w)

variable {α : Type} [Representation α]

@[fun_prop] theorem primitive_squares {a : α → List Poly} (ha : Primitive a) :
    Primitive (fun x => squares (a x)) := by unfold squares; fun_prop

@[fun_prop] theorem primitive_weighted {g : α → List Poly} {b : α → List (List Poly)}
    (hg : Primitive g) (hb : Primitive b) :
    Primitive (fun x => weighted (g x) (b x)) := by unfold weighted; fun_prop

@[fun_prop] theorem primitive_accept {g : α → List Poly} {p : α → Poly} {w : α → Witness}
    (hg : Primitive g) (hp : Primitive p) (hw : Primitive w) :
    PrimitivePred (fun x => Accept (g x) (p x) (w x)) := by unfold Accept; fun_prop

theorem verify_iff (g : List Poly) (p : Poly) (w : Witness) :
    verify g p w = true ↔ Accept g p w := decide_eq_true_iff

noncomputable section

theorem denote_squares (a : List Poly) : IsSumSq (denote (squares a)) := by
  induction a with
  | nil => exact IsSumSq.zero
  | cons p a ih =>
    rw [show squares (p :: a) = times p p ++ squares a from rfl, denote_append, denote_times]
    exact IsSumSq.sq_add _ ih

theorem squares_complete {p : MvPolynomial ℕ ℚ} (hp : IsSumSq p) :
    ∃ a, denote (squares a) = p := by
  induction hp with
  | zero => exact ⟨[], rfl⟩
  | sq_add p _ ih =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := denote_surjective p
    refine ⟨b :: a, ?_⟩
    rw [show squares (b :: a) = times b b ++ squares a from rfl, denote_append, denote_times]

theorem denote_flatMap {β : Type} (l : List β) (f : β → Poly) :
    denote (l.flatMap f) = (l.map fun i => denote (f i)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, denote_append, ih, List.map_cons, List.sum_cons]

theorem denote_weighted {n : ℕ} (g : Fin n → Poly) (b : List (List Poly)) :
    denote (weighted (List.ofFn g) b) =
      ∑ i, denote (squares (b.getD i.val [])) * denote (g i) := by
  rw [weighted, denote_flatMap, List.length_ofFn, Uniform.range_sum]
  simp only [denote_times, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt,
    dite_true, Option.getD_some]

theorem exists_accept_iff {n : ℕ} (g : Fin n → Poly) (p : Poly) :
    (∃ w, Accept (List.ofFn g) p w) ↔ Certified (fun i => denote (g i)) (denote p) := by
  simp only [Accept, equal_iff, denote_append, denote_const, map_neg, ← sub_eq_add_neg,
    denote_weighted]
  constructor
  · rintro ⟨⟨δ, a, b⟩, hδ, he⟩
    exact ⟨δ, hδ, _, fun i => denote (squares (b.getD i.val [])), denote_squares a,
      fun _ => denote_squares _, he⟩
  · rintro ⟨δ, hδ, σ₀, σ, h₀, hσ, he⟩
    obtain ⟨a, rfl⟩ := squares_complete h₀
    choose b hb using fun i => squares_complete (hσ i)
    refine ⟨⟨δ, a, List.ofFn b⟩, hδ, ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt, dite_true,
      Option.getD_some, hb]
    exact he

end

end HeineShephard.Curvature.Checker
