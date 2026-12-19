module

public import HeineShephard.Effective.PrimitiveFunProp
public import HeineShephard.Effective.GridCorrectness
public import HeineShephard.Effective.EffectiveNets
public import Mathlib.Data.List.OfFn

/-!
# Dimension-independent list programs

Function spaces indexed by a fixed Fin n have a primitive encoding, but that
fact alone does not give a single program when n varies. We use ordinary
lists and verify all conversions to the dimension-indexed geometry. Every
closure rule below constructs a Mathlib primitive-recursive program on the
surjective codes in MixedVolume.Represented.
-/

@[expose] public section

namespace HeineShephard.Uniform

open MixedVolume MixedVolume.Represented VolumePolynomials

variable {α β γ : Type} {n : ℕ}

/-- All choices from a list of lists in the same order as the finite-vector
implementation of Cartesian products. -/
def choices (l : List (List α)) : List (List α) :=
  l.foldr (fun a rest => a.flatMap (fun x => rest.map (x :: ·))) [[]]

@[simp] theorem choices_nil : choices ([] : List (List α)) = [[]] := rfl

@[simp] theorem choices_cons (a : List α) (l : List (List α)) :
    choices (a :: l) = a.flatMap (fun x => (choices l).map (x :: ·)) := rfl

theorem choices_pack (L : Fin n → List α) (f : α → β) :
    choices (List.ofFn fun i => (L i).map f) =
      (RationalHulls.selections L).map (fun v => List.ofFn (f ∘ v)) := by
  induction n with
  | zero => simp [RationalHulls.selections]
  | succ n ih =>
    rw [List.ofFn_succ, choices_cons, RationalHulls.selections, List.flatMap_map, List.map_flatMap]
    have he := ih (Fin.tail L)
    simp only [Fin.tail] at he
    rw [he]
    congr 1
    funext x
    simp only [Function.comp_def, List.map_map, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

/-- Cartesian powers without a hidden dimension parameter. -/
def powers (n : ℕ) (l : List α) := choices ((List.range n).map (fun _ => l))

theorem powers_pack (n : ℕ) (l : List α) (f : α → β) :
    powers n (l.map f) =
      (RationalHulls.selections (fun _ : Fin n => l)).map (fun v => List.ofFn (f ∘ v)) := by
  rw [powers, EliminationCorrectness.range_map]
  exact choices_pack _ _

theorem powers_eq (n : ℕ) (l : List α) :
    powers n l = (RationalHulls.selections (fun _ : Fin n => l)).map List.ofFn := by
  simpa using powers_pack n l id

/-- Reading a word as a vector always takes exactly d coordinates. -/
def read (d : ℕ) (z : α) (w : List α) : Fin d → α := fun i => w.getD i z

@[simp] theorem read_ofFn (z : α) (v : Fin n → α) : read n z (List.ofFn v) = v := by
  funext i
  simp [read, List.getD_eq_getElem?_getD, i.isLt]

theorem range_sum {R : Type} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [EliminationCorrectness.range_map, List.sum_ofFn]

section Programs

variable [Representation α] [Representation β] [Representation γ]

@[fun_prop] theorem primitive_choices {f : α → List (List β)} (hf : Primitive f) :
    Primitive (fun x => choices (f x)) := by
  unfold choices
  fun_prop

@[fun_prop] theorem primitive_powers {n : α → ℕ} {l : α → List β}
    (hn : Primitive n) (hl : Primitive l) : Primitive (fun x => powers (n x) (l x)) := by
  unfold powers
  fun_prop

attribute [fun_prop] Primitive.list_sublists Primitive.list_take

@[fun_prop] theorem primitive_nat_sum {f : α → List ℕ} (hf : Primitive f) :
    Primitive (fun x => (f x).sum) := by
  have h : Primitive (fun x => (f x).foldr (· + ·) 0) := by fun_prop
  apply h.of_eq
  intro x
  induction f x <;> simp_all

end Programs
end HeineShephard.Uniform
