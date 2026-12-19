module

public import Mathlib.Algebra.MvPolynomial.Eval
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import TauCeti.Computability.RE
public import Mathlib.Tactic.Ring

/-! # Hilbert's tenth problem over the integers

A code is a finite sum of monomials. Each monomial has an integer
coefficient and a word in variable indices, with repetitions for powers.
The semantics uses ordinary integer polynomials with arbitrarily many
variables. Every polynomial has a code. In the enumeration proof a finite
assignment is extended by zero beyond its length.
-/

@[expose] public section

namespace HeineShephard.Hilbert

open MvPolynomial Computability

abbrev Equation := List (ℤ × List ℕ)

noncomputable def polynomial (q : Equation) : MvPolynomial ℕ ℤ :=
  (q.map fun t => C t.1 * (t.2.map X).prod).sum

def Solvable (q : Equation) : Prop := ∃ x : ℕ → ℤ, eval x (polynomial q) = 0

def scale (c : ℤ) (q : Equation) : Equation := q.map (fun t => (t.1 * c, t.2))
def times (i : ℕ) (q : Equation) : Equation := q.map (fun t => (t.1, i :: t.2))

theorem polynomial_const (c : ℤ) : polynomial [(c, [])] = C c := by
  simp [polynomial]

theorem polynomial_add (p q : Equation) : polynomial (p ++ q) = polynomial p + polynomial q := by
  simp [polynomial]

theorem polynomial_scale (c : ℤ) (q : Equation) :
    polynomial (scale c q) = polynomial q * C c := by
  induction q with
  | nil => simp [polynomial, scale]
  | cons t q h =>
    change C (t.1 * c) * (t.2.map X).prod + polynomial (scale c q) =
      (C t.1 * (t.2.map X).prod + polynomial q) * C c
    rw [map_mul, h]
    ring

theorem polynomial_times (i : ℕ) (q : Equation) :
    polynomial (times i q) = polynomial q * X i := by
  induction q with
  | nil => simp [polynomial, times]
  | cons t q h =>
    change C t.1 * (X i * (t.2.map X).prod) + polynomial (times i q) =
      (C t.1 * (t.2.map X).prod + polynomial q) * X i
    rw [h]
    ring

theorem polynomial_surjective : Function.Surjective polynomial := by
  intro P
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨[(c, [])], polynomial_const c⟩
  | add P Q hp hq =>
    obtain ⟨p, rfl⟩ := hp
    obtain ⟨q, rfl⟩ := hq
    exact ⟨p ++ q, polynomial_add p q⟩
  | mul_X P i hp =>
    obtain ⟨p, rfl⟩ := hp
    exact ⟨times i p, polynomial_times i p⟩

/-- There is no restriction on which integer solutions can be detected. -/
theorem finite_support (P : MvPolynomial ℕ ℤ) (x : ℕ → ℤ) :
    ∃ n, ∀ y : ℕ → ℤ, (∀ i < n, y i = x i) → eval y P = eval x P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, fun _ _ => by simp⟩
  | add P Q hp hq =>
    obtain ⟨n, hn⟩ := hp
    obtain ⟨m, hm⟩ := hq
    refine ⟨max n m, fun y h => ?_⟩
    rw [map_add, map_add, hn y (fun i hi => h i (lt_max_of_lt_left hi)),
      hm y (fun i hi => h i (lt_max_of_lt_right hi))]
  | mul_X P i hp =>
    obtain ⟨n, hn⟩ := hp
    refine ⟨max n (i + 1), fun y h => ?_⟩
    rw [map_mul, map_mul, hn y (fun j hj => h j (lt_max_of_lt_left hj)), eval_X, eval_X,
      h i (lt_max_of_lt_right (Nat.lt_succ_self i))]

def compute (q : Equation) (w : List ℤ) : ℤ :=
  q.foldr (fun t a => t.1 * t.2.foldr (fun i b => w.getD i 0 * b) 1 + a) 0

theorem compute_eq (q : Equation) (w : List ℤ) :
    compute q w = eval (fun i => w.getD i 0) (polynomial q) := by
  have h (v : List ℕ) : v.foldr (fun i b => w.getD i 0 * b) 1 =
      eval (fun i => w.getD i 0) (v.map X).prod := by
    induction v with
    | nil => simp
    | cons i v ih => rw [List.foldr_cons, ih, List.map_cons, List.prod_cons, map_mul, eval_X]
  induction q with
  | nil => simp [compute, polynomial]
  | cons t q ih =>
    change t.1 * t.2.foldr (fun i b => w.getD i 0 * b) 1 + compute q w =
      eval _ (C t.1 * (t.2.map X).prod + polynomial q)
    rw [map_add, map_mul, eval_C, h, ih]

theorem solvable_iff (q : Equation) : Solvable q ↔ ∃ w : List ℤ, compute q w = 0 := by
  simp only [compute_eq]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨n, hn⟩ := finite_support (polynomial q) x
    refine ⟨(List.range n).map x, (hn _ ?_).trans hx⟩
    intro i hi
    simp [List.getD_eq_getElem?_getD, hi]
  · rintro ⟨w, hw⟩
    exact ⟨_, hw⟩

end HeineShephard.Hilbert
