module

public import HeineShephard.Arithmetic.SignedMachine

/-!
# The virtual word coefficients

Indexing generators by all words while setting the coefficients of words
ending in the second digit to zero removes repeated slopes. The only
prepending operation which changes a permitted word into an excluded word
is the transition from the empty word to that single digit.
-/

@[expose] public section
noncomputable section
open Matrix MatrixMortality MatrixMortality.Undecidability
open scoped BigOperators

namespace HeineShephard.Arithmetic.Six

/-- Read the word in reverse, so prepending corresponds to one matrix
acting on the right. -/
def prob (e : Program) (w : Word) : Row :=
  initial ᵥ* wordProduct (transition e) w.reverse

@[simp] theorem prob_nil (e : Program) : prob e [] = initial := by simp [prob]

theorem prob_cons (e : Program) (a : Letter) (w : Word) :
    prob e (a :: w) = prob e w ᵥ* transition e a := by
  simp [prob, wordProduct_append, vecMul_vecMul]

theorem prob_laws (e : Program) (w : Word) :
    (∑ j, prob e w j) = 1 ∧ ∀ j, 0 < prob e w j := by
  induction w with
  | nil =>
    rw [prob_nil]
    exact ⟨initial_sum, fun j => lt_of_lt_of_le (by norm_num) (initial_bounds j).1⟩
  | cons a w ih =>
    rw [prob_cons]
    constructor
    · simp only [vecMul, dotProduct]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, transition_sum, mul_one, ih.1]
    · intro j
      exact Finset.sum_pos
        (fun i _ => mul_pos (ih.2 i)
          (lt_of_lt_of_le (by norm_num) (transition_range e a i j).1)) Finset.univ_nonempty

theorem prob_le (e : Program) (w : Word) (j : State) : prob e w j ≤ 1 := by
  have h := prob_laws e w
  exact (Finset.single_le_sum (f := prob e w) (fun i _ => (h.2 i).le)
    (Finset.mem_univ j)).trans h.1.le

def reduced (w : Word) : Prop := w.reverse.head? ≠ some 1

instance (w : Word) : Decidable (reduced w) := by unfold reduced; infer_instance

@[simp] theorem reduced_nil : reduced [] := by simp [reduced]

@[simp] theorem reduced_single (a : Letter) : reduced [a] ↔ a ≠ 1 := by
  simp [reduced]

theorem reduced_cons (a : Letter) (w : Word) (hw : w ≠ []) :
    reduced (a :: w) ↔ reduced w := by
  have hn : w.reverse ≠ [] := by simpa using hw
  unfold reduced
  rw [List.reverse_cons]
  cases h : w.reverse with
  | nil => contradiction
  | cons => simp

/-- Signed weights of the virtual generators before the geometric factor. -/
def rawWeight (e : Program) (w : Word) : Row := prob e w ᵥ* basis

theorem rawWeight_cons (e : Program) (a : Letter) (w : Word) :
    rawWeight e (a :: w) = rawWeight e w ᵥ* rawStep e a := by
  rw [rawWeight, prob_cons, rawWeight, rawStep]
  simp only [vecMul_vecMul, ← Matrix.mul_assoc, basis_inverse, one_mul]

theorem rawWeight_eq (e : Program) (w : Word) (j : State) :
    rawWeight e w j = if j = pivot then test e w.reverse else prob e w j :=
  basis_mul _ _

def bound : ℚ := 1 + ∑ j, |deficit j|

theorem bound_one : 1 ≤ bound :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem rawWeight_le (e : Program) (w : Word) (j : State) :
    |rawWeight e w j| ≤ bound := by
  rw [rawWeight_eq]
  split
  · change |∑ i, prob e w i * deficit i| ≤ _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (le_add_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 1))
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, abs_of_pos ((prob_laws e w).2 i)]
    exact mul_le_of_le_one_left (abs_nonneg _) (prob_le _ _ _)
  · rw [abs_of_pos ((prob_laws e w).2 j)]
    exact (prob_le e w j).trans bound_one

/-- Actual signed coefficient multiplying a vector of unit vertical height. -/
def mass (e : Program) (w : Word) (j : State) : ℚ :=
  if reduced w then rho e ^ w.length * rawWeight e w j else 0

@[simp] theorem mass_nil (e : Program) (j : State) : mass e [] j = start j := by
  simp [mass, rawWeight, start]

theorem mass_bound (e : Program) (w : Word) (j : State) :
    |mass e w j| ≤ rho e ^ w.length * bound := by
  unfold mass
  have h := pow_nonneg (rho_pos e).le w.length
  split
  · rw [abs_mul, abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_left (rawWeight_le _ _ _) h
  · rw [abs_zero]
    exact mul_nonneg h (zero_le_one.trans bound_one)

theorem mass_retained (e : Program) {j : State} (hj : j ≠ pivot)
    (w : Word) (hw : reduced w) : 0 < mass e w j := by
  rw [mass, ite_eq_left hw, rawWeight_eq, ite_eq_right hj]
  exact mul_pos (pow_pos (rho_pos e) _) ((prob_laws _ _).2 _)

theorem mass_nonneg {e : Program} (he : ¬ CodeHalts e) (w : Word) (j : State) :
    0 ≤ mass e w j := by
  unfold mass
  split
  · apply mul_nonneg (pow_nonneg (rho_pos e).le _)
    rw [rawWeight_eq]
    split
    · exact (nonhalting_iff e).mp he _
    · exact ((prob_laws _ _).2 _).le
  · exact le_rfl

theorem nonhalting_of_mass {e : Program}
    (h : ∀ w, 0 ≤ mass e w pivot) : ¬ CodeHalts e := by
  apply (nonhalting_iff e).mpr
  intro w
  by_cases hr : reduced w.reverse
  · have h' := h w.reverse
    rw [mass, ite_eq_left hr, rawWeight_eq, ite_eq_left rfl, List.reverse_reverse] at h'
    exact nonneg_of_mul_nonneg_right h' (pow_pos (rho_pos _) _)
  · simp only [reduced, List.reverse_reverse, ne_eq, not_not] at hr
    cases w with
    | nil => simp at hr
    | cons a w =>
      simp only [List.head?_cons, Option.some.injEq] at hr
      subst a
      exact second_rejected e w

theorem mass_cons_regular (e : Program) (a : Letter) (w : Word) (j : State)
    (h : reduced (a :: w) ↔ reduced w) :
    mass e (a :: w) j = 5 * ∑ i, coeff e a j i * mass e w i := by
  by_cases hw : reduced w
  · simp only [mass, ite_eq_left (h.mpr hw), ite_eq_left hw, List.length_cons, pow_succ,
      rawWeight_cons, vecMul, dotProduct, coeff]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [rho]
    ring
  · simp [mass, hw, h]

theorem mass_cons (e : Program) (a : Letter) (w : Word) (j : State) :
    mass e (a :: w) j = 5 * ∑ i, coeff e a j i * mass e w i -
      if a = 1 ∧ w = [] then start j - source e j else 0 := by
  by_cases hw : w = []
  · subst w
    by_cases ha : a = 1
    · subst a
      rw [ite_eq_left ⟨rfl, rfl⟩]
      simp only [mass_nil, source]
      have hz : mass e [1] j = 0 := by simp [mass]
      rw [hz]
      ring
    · rw [ite_eq_right (fun h => ha h.1), sub_zero]
      apply mass_cons_regular
      simp [ha]
  · rw [ite_eq_right (fun h => hw h.2), sub_zero]
    exact mass_cons_regular e a w j (reduced_cons a w hw)

end HeineShephard.Arithmetic.Six
