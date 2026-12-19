module

public import HeineShephard.Arithmetic.General.Signed

/-! # Signed masses of the reduced words

Removing trailing second letters avoids repeated slopes. The resulting
correction occurs only for the transition from the empty word to [1].
Positivity of the initial row is not required. -/

@[expose] public section
noncomputable section
open Matrix MatrixMortality

namespace HeineShephard.Arithmetic.General

variable {s m : ℕ}

/-- Read the word in reverse, so prepending corresponds to one matrix
acting on the right. -/
def prob (e : Program s m) (w : Word s) : Row m :=
  initial e ᵥ* wordProduct (transition e) w.reverse

@[simp] theorem prob_nil (e : Program s m) : prob e [] = initial e := by simp [prob]

theorem prob_cons (e : Program s m) (a : Letter s) (w : Word s) :
    prob e (a :: w) = prob e w ᵥ* transition e a := by
  simp [prob, wordProduct_append, vecMul_vecMul]

theorem prob_laws (e : Program s m) [h : Proper e] (w : Word s) :
    (∑ j, prob e w j) = 1 ∧ ∀ j, 0 ≤ prob e w j := by
  refine ⟨sum_prob e h.stochastic w.reverse, ?_⟩
  induction w with
  | nil => rw [prob_nil]; exact h.stochastic.nonneg
  | cons a w ih =>
    rw [prob_cons]
    exact fun j => Finset.sum_nonneg fun i _ => mul_nonneg (ih i) (h.stochastic.positive a i j).le

theorem prob_pos (e : Program s m) [h : Proper e] (w : Word s) (hw : w ≠ [])
    (j : State m) : 0 < prob e w j := by
  cases w with
  | nil => contradiction
  | cons a w =>
    rw [prob_cons]
    obtain ⟨hs,hn⟩ := prob_laws e w
    obtain ⟨i,hi⟩ : ∃ i, 0 < prob e w i := by
      by_contra! hn'
      have hu := Finset.sum_nonpos (s := Finset.univ) (f := prob e w) (fun i _ => hn' i)
      linarith
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hn i) (h.stochastic.positive a i j).le)
      ⟨i, Finset.mem_univ i, mul_pos hi (h.stochastic.positive a i j)⟩

theorem prob_le (e : Program s m) [Proper e] (w : Word s) (j : State m) : prob e w j ≤ 1 := by
  have h := prob_laws e w
  exact (Finset.single_le_sum (f := prob e w) (fun i _ => h.2 i)
    (Finset.mem_univ j)).trans h.1.le

def reduced (w : Word s) : Prop := w.reverse.head? ≠ some 1

instance (w : Word s) : Decidable (reduced w) := by unfold reduced; infer_instance

@[simp] theorem reduced_nil : reduced ([] : Word s) := by simp [reduced]

@[simp] theorem reduced_single (a : Letter s) : reduced [a] ↔ a ≠ 1 := by
  simp [reduced]

theorem reduced_cons (a : Letter s) (w : Word s) (hw : w ≠ []) :
    reduced (a :: w) ↔ reduced w := by
  have hn : w.reverse ≠ [] := by simpa using hw
  unfold reduced
  rw [List.reverse_cons]
  cases h : w.reverse with
  | nil => contradiction
  | cons => simp

/-- Signed weights of the virtual generators before the geometric factor. -/
def rawWeight (e : Program s m) (w : Word s) : Row m := prob e w ᵥ* basis e

theorem rawWeight_cons (e : Program s m) [Proper e] (a : Letter s) (w : Word s) :
    rawWeight e (a :: w) = rawWeight e w ᵥ* rawStep e a := by
  rw [rawWeight, prob_cons, rawWeight, rawStep]
  simp only [vecMul_vecMul, ← Matrix.mul_assoc, basis_inverse, one_mul]

theorem rawWeight_eq (e : Program s m) (w : Word s) (j : State m) :
    rawWeight e w j = if j = pivot e then test e w.reverse else prob e w j :=
  basis_mul _ _ _

def bound (e : Program s m) : ℚ := 1 + ∑ j, |deficit e j|

theorem bound_one (e : Program s m) : 1 ≤ bound e :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem rawWeight_le (e : Program s m) [Proper e] (w : Word s) (j : State m) :
    |rawWeight e w j| ≤ bound e := by
  rw [rawWeight_eq]
  split
  · change |∑ i, prob e w i * deficit e i| ≤ _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (le_add_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 1))
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, abs_of_nonneg ((prob_laws e w).2 i)]
    exact mul_le_of_le_one_left (abs_nonneg _) (prob_le _ _ _)
  · rw [abs_of_nonneg ((prob_laws e w).2 j)]
    exact (prob_le e w j).trans (bound_one e)

/-- Actual signed coefficient multiplying a vector of unit vertical height. -/
def mass (e : Program s m) (w : Word s) (j : State m) : ℚ :=
  if reduced w then rho e ^ w.length * rawWeight e w j else 0

@[simp] theorem mass_nil (e : Program s m) (j : State m) : mass e [] j = start e j := by
  simp [mass, rawWeight, start]

theorem mass_bound (e : Program s m) [Proper e] (w : Word s) (j : State m) :
    |mass e w j| ≤ rho e ^ w.length * bound e := by
  unfold mass
  have h := pow_nonneg (rho_pos e).le w.length
  split
  · rw [abs_mul, abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_left (rawWeight_le _ _ _) h
  · rw [abs_zero]
    exact mul_nonneg h (zero_le_one.trans (bound_one e))

theorem mass_retained (e : Program s m) [Proper e] {j : State m} (hj : j ≠ pivot e)
    (w : Word s) (hw : reduced w) (hne : w ≠ []) : 0 < mass e w j := by
  rw [mass, ite_eq_left hw, rawWeight_eq, ite_eq_right hj]
  exact mul_pos (pow_pos (rho_pos e) _) (prob_pos e w hne j)

theorem mass_nonneg {e : Program s m} [Proper e] (he : Empty e) (w : Word s) (j : State m) :
    0 ≤ mass e w j := by
  unfold mass
  split
  · apply mul_nonneg (pow_nonneg (rho_pos e).le _)
    rw [rawWeight_eq]
    split
    · rw [test_eq e (Proper.stochastic (e := e))]
      exact sub_nonneg.mpr (he _)
    · exact (prob_laws e w).2 _
  · exact le_rfl

theorem empty_of_mass {e : Program s m} [hp : Proper e]
    (h : ∀ w, 0 ≤ mass e w (pivot e)) : Empty e := by
  have hl (w : Word s) (hw : reduced w.reverse) : ¬Accept e w := by
    have h' := h w.reverse
    rw [mass, ite_eq_left hw, rawWeight_eq, ite_eq_left rfl, List.reverse_reverse,
      test_eq e hp.stochastic] at h'
    exact not_lt.mpr (sub_nonneg.mp (nonneg_of_mul_nonneg_right h' (pow_pos (rho_pos _) _)))
  apply (empty_iff _).mpr
  intro ha
  rcases hp.promise ha with hnil|⟨a,w,ha,hw⟩
  · exact hl [] (by simp) hnil
  · apply hl (a :: w) _ hw
    simp only [reduced, List.reverse_reverse, List.head?_cons]
    intro he
    have hh : a = 1 := Option.some.inj he
    subst a
    exact ha (by simp)

theorem mass_cons_regular (e : Program s m) [Proper e] (a : Letter s) (w : Word s) (j : State m)
    (h : reduced (a :: w) ↔ reduced w) :
    mass e (a :: w) j = qQ s * ∑ i, coeff e a j i * mass e w i := by
  by_cases hw : reduced w
  · simp only [mass, ite_eq_left (h.mpr hw), ite_eq_left hw, List.length_cons, pow_succ,
      rawWeight_cons, vecMul, dotProduct, coeff]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [rho]
    ring
  · simp [mass, hw, h]

theorem mass_cons (e : Program s m) [Proper e] (a : Letter s) (w : Word s) (j : State m) :
    mass e (a :: w) j = qQ s * ∑ i, coeff e a j i * mass e w i -
      if a = 1 ∧ w = [] then start e j - source e j else 0 := by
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

end HeineShephard.Arithmetic.General
