module

public import HeineShephard.Curvature.UniformWords
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Primitive-recursive rational polynomial arithmetic

For finite certificate checking use a sparse list of rational terms.
Each monomial is a word of variable indices, with repetitions indicating
multiplicity. Products concatenate words. Equality checks the summed
coefficient of every monomial occurring on either side, without requiring
sorted or reduced inputs.
-/

@[expose] public section

namespace HeineShephard.Curvature.Checker

open MixedVolume.Represented MvPolynomial

abbrev Word := List ℕ
abbrev Term := ℚ × Word
abbrev Poly := List Term

def const (q : ℚ) : Poly := [(q, [])]

def atom (i : ℕ) : Poly := [(1, [i])]

def times (p q : Poly) : Poly :=
  p.flatMap fun m => q.map fun n => (m.1 * n.1, m.2 ++ n.2)

def frequency (w : Word) (i : ℕ) := (w.filter fun j => j = i).length

def Same (w v : Word) := AllMem (w ++ v) fun i => frequency w i = frequency v i

instance (w v : Word) : Decidable (Same w v) := by unfold Same; infer_instance

def coefficient (p : Poly) (w : Word) :=
  (p.map fun m => if Same m.2 w then m.1 else 0).sum

def Equal (p q : Poly) := AllMem (p ++ q) fun m => coefficient p m.2 = coefficient q m.2

instance (p q : Poly) : Decidable (Equal p q) := by unfold Equal; infer_instance

section Programs

variable {α : Type} [Representation α] {p q : α → Poly} {w v : α → Word}

@[fun_prop] theorem primitive_const {f : α → ℚ} (hf : Primitive f) :
    Primitive (fun x => const (f x)) := by unfold const; fun_prop

@[fun_prop] theorem primitive_atom {f : α → ℕ} (hf : Primitive f) :
    Primitive (fun x => atom (f x)) := by unfold atom; fun_prop

@[fun_prop] theorem primitive_times (hp : Primitive p) (hq : Primitive q) :
    Primitive (fun x => times (p x) (q x)) := by unfold times; fun_prop

@[fun_prop] theorem primitive_same (hw : Primitive w) (hv : Primitive v) :
    PrimitivePred (fun x => Same (w x) (v x)) := by unfold Same frequency; fun_prop

@[fun_prop] theorem primitive_coefficient (hp : Primitive p) (hw : Primitive w) :
    Primitive (fun x => coefficient (p x) (w x)) := by unfold coefficient; fun_prop

@[fun_prop] theorem primitive_equal (hp : Primitive p) (hq : Primitive q) :
    PrimitivePred (fun x => Equal (p x) (q x)) := by unfold Equal; fun_prop

end Programs

noncomputable section

def powers (w : Word) : ℕ →₀ ℕ := (w.map fun i => Finsupp.single i 1).sum

def term (m : Term) : MvPolynomial ℕ ℚ := monomial (powers m.2) m.1

def denote (p : Poly) : MvPolynomial ℕ ℚ := (p.map term).sum

theorem powers_apply (w : Word) (i : ℕ) : powers w i = frequency w i := by
  induction w with
  | nil => simp [powers, frequency]
  | cons j w ih =>
    have he : powers (j :: w) = Finsupp.single j 1 + powers w := by simp [powers]
    rw [he, Finsupp.add_apply, ih]
    by_cases h : j = i <;> simp [frequency, h, add_comm]

theorem frequency_zero {w : Word} {i : ℕ} (h : i ∉ w) : frequency w i = 0 := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    simp only [List.mem_cons, not_or] at h
    obtain ⟨h₁, h₂⟩ := h
    simpa [frequency, Ne.symm h₁] using ih h₂

theorem same_iff (v w : Word) : Same v w ↔ powers v = powers w := by
  unfold Same
  simp only [← powers_apply]
  constructor
  · intro h
    ext i
    by_cases hi : i ∈ v ++ w
    · exact h i hi
    simp only [List.mem_append, not_or] at hi
    rw [powers_apply, powers_apply, frequency_zero hi.1, frequency_zero hi.2]
  · intro h i _
    rw [h]

@[simp] theorem denote_cons (m : Term) (p : Poly) : denote (m :: p) = term m + denote p := by
  simp [denote]

@[simp] theorem denote_nil : denote [] = 0 := rfl

@[simp] theorem denote_const (q : ℚ) : denote (const q) = C q := by
  simp [const, term, powers]

@[simp] theorem denote_atom (i : ℕ) : denote (atom i) = X i := by
  simp [atom, term, powers, X]

@[simp] theorem denote_append (p q : Poly) : denote (p ++ q) = denote p + denote q := by
  simp [denote]

private theorem term_mul (m n : Term) :
    term (m.1 * n.1, m.2 ++ n.2) = term m * term n := by
  simp [term, powers, monomial_mul_monomial]

@[simp] theorem denote_times (p q : Poly) : denote (times p q) = denote p * denote q := by
  have h (m : Term) :
      denote (q.map fun n => (m.1 * n.1, m.2 ++ n.2)) = term m * denote q := by
    induction q with
    | nil => simp
    | cons n q ih => rw [List.map_cons, denote_cons, ih, term_mul, denote_cons, mul_add]
  induction p with
  | nil => simp [times]
  | cons m p ih =>
    rw [show times (m :: p) q = (q.map fun n => (m.1 * n.1, m.2 ++ n.2)) ++ times p q
      from rfl, denote_append, h, ih, denote_cons, add_mul]

theorem denote_surjective : Function.Surjective denote := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨const a, denote_const _⟩
  | add _ _ hp hq =>
    obtain ⟨p, rfl⟩ := hp
    obtain ⟨q, rfl⟩ := hq
    exact ⟨p ++ q, denote_append _ _⟩
  | mul_X _ i hp =>
    obtain ⟨p, rfl⟩ := hp
    exact ⟨times p (atom i), by simp⟩

theorem coefficient_eq (p : Poly) (w : Word) :
    coefficient p w = (denote p).coeff (powers w) := by
  induction p with
  | nil => simp [coefficient]
  | cons m p ih =>
    simp only [coefficient, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, denote_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, term, coeff_monomial]
    simp only [same_iff]

private theorem coeff_zero {p : Poly} {e : ℕ →₀ ℕ} (h : ∀ m ∈ p, powers m.2 ≠ e) :
    (denote p).coeff e = 0 := by
  induction p with
  | nil => simp
  | cons m p ih =>
    rw [denote_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih (fun n hn => h n (List.mem_cons_of_mem _ hn)), term,
      coeff_monomial, ite_eq_right (h m (by simp)), add_zero]

theorem equal_iff (p q : Poly) : Equal p q ↔ denote p = denote q := by
  simp only [Equal, AllMem, coefficient_eq]
  refine ⟨fun h => ?_, fun h _ _ => by rw [h]⟩
  apply MvPolynomial.ext
  intro e
  by_cases he : ∃ m ∈ p ++ q, powers m.2 = e
  · obtain ⟨m, hm, rfl⟩ := he
    exact h m hm
  push Not at he
  rw [coeff_zero (fun m hm => he m (List.mem_append_left _ hm)),
    coeff_zero (fun m hm => he m (List.mem_append_right _ hm))]

end

end HeineShephard.Curvature.Checker
