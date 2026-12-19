module

public import HeineShephard.Curvature.CompilerOps

/-!
# Separating a block of auxiliary variables

The first d indices of the sparse polynomial carry the spherical
variables. Later slots carry the coefficient and moment variables,
and sometimes another block of n formal parameters. The same splitting
operation is used twice for (4.8).
-/

@[expose] public section

namespace HeineShephard.Curvature.Checker

open MvPolynomial MixedVolume.Represented

abbrev Ring := MvPolynomial ℕ ℚ

def counts (d : ℕ) (w : Word) : Word := (List.range d).map fun i => frequency w i

def shiftDown (d : ℕ) (w : Word) : Word :=
  (w.filter fun i => d ≤ i).map fun i => i - d

def shiftUp (d : ℕ) (p : Poly) : Poly :=
  p.map fun m => (m.1, m.2.map (d + ·))

variable {d : ℕ} {α : Type} [Representation α]

@[fun_prop] theorem primitive_counts {d : α → ℕ} {w : α → Word} (hd : Primitive d) (hw : Primitive w) :
    Primitive (fun x => counts (d x) (w x)) := by unfold counts frequency; fun_prop

@[fun_prop] theorem primitive_shiftDown {d : α → ℕ} {w : α → Word}
    (hd : Primitive d) (hw : Primitive w) :
    Primitive (fun x => shiftDown (d x) (w x)) := by unfold shiftDown; fun_prop

@[fun_prop] theorem effective_shiftUp {d : α → ℕ} {p : α → Poly}
    (hd : Effective d) (hp : Effective p) :
    Effective (fun x => shiftUp (d x) (p x)) := by unfold shiftUp; fun_prop

noncomputable section

def separate (d : ℕ) : Ring →ₐ[ℚ] MvPolynomial (Fin d) Ring :=
  aeval fun i => if h : i < d then X ⟨i,h⟩ else C (X (i-d))

theorem separate_C (d : ℕ) (q : ℚ) : separate d (C q) = C (C q) := by
  rw [separate, aeval_C]
  rfl

theorem separate_X (i : Fin d) : separate d (X i.val) = X i := by
  simp [separate, i.isLt]

theorem separate_X_add (d i : ℕ) : separate d (X (d+i)) = C (X i) := by
  simp [separate]

theorem term_cons (i : ℕ) (w : Word) (q : ℚ) :
    term (q, i :: w) = X i * term (q,w) := by
  simp [term, powers, X, monomial_mul_monomial]

theorem separate_shiftUp (d : ℕ) (p : Poly) :
    separate d (denote (shiftUp d p)) = C (denote p) := by
  have h (q : ℚ) (w : Word) : separate d (term (q, w.map (d + ·))) = C (term (q,w)) := by
    induction w with
    | nil => simp [term, powers]
    | cons i w ih => rw [List.map_cons, term_cons, map_mul, separate_X_add, ih, term_cons, map_mul]
  induction p with
  | nil => simp [shiftUp]
  | cons m p ih =>
    rw [show shiftUp d (m :: p) = (m.1, m.2.map (d + ·)) :: shiftUp d p from rfl,
      denote_cons, map_add, h, ih, denote_cons, map_add]

def degrees (d : ℕ) (w : Word) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => frequency w i.val

theorem degrees_apply (w : Word) (i : Fin d) : degrees d w i = frequency w i.val := rfl

theorem counts_eq (d : ℕ) (w : Word) :
    counts d w = Data.exponentList (degrees d w) := by
  rw [counts, MixedVolume.EliminationCorrectness.range_map]
  rfl

theorem degrees_cons_lt (i : Fin d) (w : Word) :
    degrees d (i.val :: w) = Finsupp.single i 1 + degrees d w := by
  ext j
  rw [Finsupp.add_apply, degrees_apply, degrees_apply]
  by_cases h : i = j
  · subst i
    simp [frequency, add_comm]
  simp [frequency, h, show i.val ≠ j.val from fun he => h (Fin.ext he)]

theorem degrees_cons_ge {i : ℕ} (h : d ≤ i) (w : Word) :
    degrees d (i :: w) = degrees d w := by
  ext j
  simp [degrees_apply, frequency, show i ≠ j.val from by omega]

theorem separate_term (d : ℕ) (q : ℚ) (w : Word) :
    separate d (term (q,w)) =
      monomial (degrees d w) (term (q, shiftDown d w)) := by
  induction w with
  | nil =>
    have he : degrees d [] = 0 := by ext i; simp [degrees_apply, frequency]
    simp [he, term, shiftDown, powers]
  | cons i w ih =>
    rw [term_cons, map_mul, ih]
    by_cases hi : i < d
    · rw [separate_X ⟨i,hi⟩, degrees_cons_lt ⟨i,hi⟩]
      have ht : shiftDown d (i :: w) = shiftDown d w := by simp [shiftDown, not_le.mpr hi]
      rw [ht, X, monomial_mul_monomial, one_mul]
    · have hs : separate d (X i) = C (X (i-d)) := by simp [separate, hi]
      have ht : shiftDown d (i :: w) = (i - d) :: shiftDown d w := by
        simp [shiftDown, le_of_not_gt hi]
      rw [hs, degrees_cons_ge (le_of_not_gt hi), ht, term_cons, C_mul_monomial]

end

end HeineShephard.Curvature.Checker
