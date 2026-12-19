module

public import HeineShephard.Arithmetic.SixTransition

/-!
# Primitive-recursive six-state source for the geometric reduction

The transition matrices act on probability *rows*. The signed terminal
column directly records the deficit. A negative value means acceptance.
The source is the earlier verified Neary compiler. This construction
makes the second letter an eraser, so every accepted word has the prefix
required in §6.1.
-/

@[expose] public section
noncomputable section
open Matrix MixedVolume MixedVolume.FractionalWords MatrixMortality
open MatrixMortality.Undecidability
open scoped BigOperators

namespace HeineShephard.Arithmetic.Six

abbrev Letter := Fin 4
abbrev Word := List Letter
abbrev Program := Nat.Partrec.Code

def initial := bary (moments [] [])

theorem initial_sum : ∑ i, initial i = 1 := bary_sum _

theorem initial_bounds (i : Fin 6) : 1/12 ≤ initial i ∧ initial i ≤ 1/4 := by
  apply bary_bounds (x := moments [] [])
  intro j
  fin_cases j <;> norm_num [moments]

def swap : Letter ≃ Letter := Equiv.swap 1 2

def width : ℕ := UniversalNeary.source.width
def upper (a : Letter) : List Bool := nearyUpper width (nearyTileOfFin (swap a))
def lower (e : Program) (a : Letter) : List Bool :=
  nearyLower width (UniversalNeary.source.body e) (nearyTileOfFin (swap a))
def marker : List Bool := nearyMarker width

def transition (e : Program) (a : Letter) : Trans :=
  step (coded (upper a)) (coded (lower e a))

theorem transition_range (e : Program) (a : Letter) (i j : Fin 6) :
    1/12 ≤ transition e a i j ∧ transition e a i j ≤ 1/4 :=
  step_bound (nearyUpper_ne_nil width (nearyTileOfFin (swap a)))
    (nearyLower_ne_nil width _ (nearyTileOfFin (swap a))) _ _

theorem transition_sum (e : Program) (a : Letter) (i : Fin 6) :
    ∑ j, transition e a i j = 1 := step_sum _ _ _

theorem transition_primrec (a : Letter) (i j : Fin 6) :
    RationalPrimrec (fun e => transition e a i j) := by
  apply step_primrec (u := fun _ => coded (upper a)) (v := fun e => coded (lower e a))
    (Primrec.const _)
  exact coded_primrec.comp ((nearyLower_primrec width (nearyTileOfFin (swap a))).comp
    UniversalNeary.source.body_primrec)

def signed (x : Moments) : ℚ := x 1 + x 3 - 2 * x 4

theorem signed_moments (u v : List Bool) :
    signed (moments u v) = -score u v := by
  simp [signed, moments, score]
  ring

def deficit (j : Fin 6) : ℚ := signed (prepend (coded marker) [] (vertex j))

theorem deficit_eq (x : Moments) :
    bary x ⬝ᵥ deficit = signed (prepend (coded marker) [] x) := by
  have h := prepend_interp (coded marker) []
  exact (((h 1).add (h 3)).sub ((h 4).mul 2)) x

theorem row_word (e : Program) (w : Word) (u v : List Bool) :
    bary (moments (coded u) (coded v)) ᵥ* wordProduct (transition e) w =
      bary (moments (coded (u ++ spell upper w)) (coded (v ++ spell (lower e) w))) := by
  induction w generalizing u v with
  | nil => simp [spell]
  | cons a w ih =>
    rw [wordProduct_cons, ← Matrix.vecMul_vecMul, transition, step_act, prepend_moments,
      ← coded_append, ← coded_append, ih]
    simp [spell, List.append_assoc]

def test (e : Program) (w : Word) : ℚ :=
  (initial ᵥ* wordProduct (transition e) w) ⬝ᵥ deficit

theorem test_formula (e : Program) (w : Word) :
    test e w = -score (coded (spell upper w ++ marker)) (coded (spell (lower e) w)) := by
  change (bary (moments (coded []) (coded [])) ᵥ* wordProduct (transition e) w) ⬝ᵥ deficit = _
  rw [row_word, List.nil_append, List.nil_append, deficit_eq, prepend_moments,
    List.nil_append, ← coded_append, signed_moments]

theorem accepts_iff (e : Program) (w : Word) :
    test e w < 0 ↔ spell upper w ++ marker = spell (lower e) w := by
  rw [test_formula, neg_lt_zero, score_pos_iff, coded_injective.eq_iff]

theorem empty_rejected (e : Program) : 0 < test e [] := by
  rw [test_formula, neg_pos]
  apply score_neg_of_ne
  intro h
  have h' := coded_injective h
  simp [spell, marker, nearyMarker] at h'

theorem deficit_nonzero : ∃ j, deficit j ≠ 0 := by
  by_contra! h
  have h' := empty_rejected Nat.Partrec.Code.zero
  simp [test, dotProduct, h] at h'

/-- Letter `1 : Fin 4` is the paper's digit 2. Its lower tile starts
with false, whereas the upper tile starts with true. -/
theorem second_rejected (e : Program) (w : Word) : 0 ≤ test e (1 :: w) := by
  rw [← not_lt, accepts_iff]
  have hs : swap 1 = 2 := Equiv.swap_apply_left 1 2
  have hu : upper 1 = [true] ++ List.replicate width false ++ [true] := by
    rw [upper, hs]
    rfl
  have hl : lower e 1 = [false] := by
    rw [lower, hs]
    rfl
  simp [spell, hu, hl]

theorem accepts_iff_neary (e : Program) :
    (∃ w, test e w < 0) ↔
      (nearyGPCP4 width (UniversalNeary.source.body e)).Solvable := by
  let q := nearyGPCP4 width (UniversalNeary.source.body e)
  have hup : upper = q.upper ∘ swap := rfl
  have hlo : lower e = q.lower ∘ swap := rfl
  have hp (w : Word) : test e w < 0 ↔
      spell q.upper (w.map swap) ++ marker = spell q.lower (w.map swap) := by
    rw [accepts_iff, hup, hlo, spell_comp_map, spell_comp_map]
  change (∃ w, test e w < 0) ↔ ∃ w,
    [] ++ spell q.upper w ++ marker = [] ++ spell q.lower w ++ []
  simp only [List.nil_append, List.append_nil]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨_, (hp w).mp hw⟩
  · rintro ⟨w, hw⟩
    refine ⟨w.map swap.symm, (hp _).mpr ?_⟩
    simpa [List.map_map] using hw

/-- A fixed positive initial distribution and a fixed nonzero deficit
column suffice. Only the four positive stochastic matrices depend on the
program, by primitive-recursive rational functions. -/
theorem halts_iff (e : Program) : CodeHalts e ↔ ∃ w, test e w < 0 := by
  rw [accepts_iff_neary]
  exact (UniversalNeary.gpcp4Reduction.target_iff_source e).symm

theorem nonhalting_iff (e : Program) : ¬ CodeHalts e ↔ ∀ w, 0 ≤ test e w := by
  simp only [halts_iff, not_exists, not_lt]

end HeineShephard.Arithmetic.Six
