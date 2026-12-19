module

public import HeineShephard.Arithmetic.Probabilities
public import HeineShephard.Arithmetic.SeriesSupport

/-!
# Directions of the planar zonotope generators

The maps t ↦ (a+t)/5 have disjoint images on [1/4,1], and the second
has fixed point 1/2. The counting argument and first-letter
decomposition are adapted from the earlier mixed-volume development
(`automaton_words` and `automaton_recurrence`).
-/

@[expose] public section
noncomputable section
open MatrixMortality.Undecidability
open scoped BigOperators

namespace HeineShephard.Arithmetic.Six

abbrev Plane := ℝ × ℝ
abbrev Body2 := ConvexBody Plane
abbrev Dual := Plane →L[ℝ] ℝ

def digit (a : Letter) : ℝ := a.val + 1

theorem digit_range (a : Letter) : 1 ≤ digit a ∧ digit a ≤ 4 := by
  unfold digit
  have h : (a.val : ℝ) ≤ 3 := by exact_mod_cast (show a.val ≤ 3 by omega)
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a.val]

theorem digit_gap {a b : Letter} (h : a < b) : digit a + 1 ≤ digit b := by
  have h' : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast (show a.val + 1 ≤ b.val from h)
  unfold digit
  linarith

@[simp] theorem digit_second : digit 1 = 2 := by norm_num [digit]

def slope : Word → ℝ
  | [] => 1/2
  | a :: w => (digit a + slope w) / 5

@[simp] theorem slope_empty : slope [] = 1/2 := rfl
theorem slope_cons (a : Letter) (w : Word) : slope (a :: w) = (digit a + slope w)/5 := rfl

theorem slope_bounds (w : Word) : 1/4 ≤ slope w ∧ slope w ≤ 1 := by
  induction w with
  | nil => norm_num
  | cons a w ih =>
    rw [slope_cons]
    constructor <;> linarith [ih.1, ih.2, (digit_range a).1, (digit_range a).2]

theorem slope_lt {a b : Letter} (hab : a < b) (w v : Word) :
    slope (a :: w) < slope (b :: v) := by
  rw [slope_cons, slope_cons]
  linarith [digit_gap hab, (slope_bounds w).2, (slope_bounds v).1]

theorem slope_cons_inj {a b : Letter} {w v : Word}
    (h : slope (a :: w) = slope (b :: v)) :
    a = b ∧ slope w = slope v := by
  have ha : a = b := le_antisymm
    (le_of_not_gt (fun h' => (slope_lt h' v w).ne h.symm))
    (le_of_not_gt (fun h' => (slope_lt h' w v).ne h))
  subst b
  rw [slope_cons, slope_cons] at h
  exact ⟨rfl, by linarith⟩

theorem reduced_tail {a : Letter} {w : Word} (h : reduced (a :: w)) : reduced w := by
  by_cases hw : w = []
  · subst w
    exact reduced_nil
  exact (reduced_cons _ _ hw).mp h

@[simp] theorem slope_second : slope [1] = slope [] := by
  rw [slope_cons, digit_second, slope_empty]
  norm_num

theorem reduced_empty {w : Word} (hw : reduced w) (h : slope w = slope []) :
    w = [] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨ha, ht⟩ := slope_cons_inj (h.trans slope_second.symm)
    subst a
    have h' := ih (reduced_tail hw) ht
    subst w
    simp at hw

theorem reduced_injective {w v : Word} (hw : reduced w) (hv : reduced v)
    (h : slope w = slope v) : w = v := by
  induction w generalizing v with
  | nil => exact (reduced_empty hv h.symm).symm
  | cons a w ih =>
    cases v with
    | nil => exact reduced_empty hw h
    | cons b v =>
      obtain ⟨rfl, ht⟩ := slope_cons_inj h
      exact congrArg (List.cons a) (ih (reduced_tail hw) (reduced_tail hv) ht)

/-- Unscaled endomorphism. The signed coefficients absorb its small scalar. -/
def branch (a : Letter) : Plane →L[ℝ] Plane where
  toFun x := (x.1 + digit a * x.2, 5 * x.2)
  map_add' x y := by ext <;> simp [mul_add, add_assoc, add_left_comm]
  map_smul' r x := by ext <;> simp [mul_add, mul_left_comm]
  cont := by fun_prop

@[simp] theorem branch_apply (a : Letter) (x : Plane) :
    branch a x = (x.1 + digit a * x.2, 5*x.2) := rfl

def dir (w : Word) : Plane := (slope w, 1)

theorem dir_norm (w : Word) : ‖dir w‖ = 1 := by
  change max ‖slope w‖ ‖(1 : ℝ)‖ = 1
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(slope_bounds w).1]),
    norm_one, max_eq_right (slope_bounds w).2]

theorem branch_dir (a : Letter) (w : Word) :
    branch a (dir w) = (5 : ℝ) • dir (a :: w) := by
  ext <;> simp [dir, slope_cons]; ring

theorem branch_norm (a : Letter) (x : Plane) :
    ‖branch a x‖ ≤ 5 * ‖x‖ := by
  have hx : |x.1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_fst_le x
  have hy : |x.2| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_snd_le x
  rw [branch_apply, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  apply max_le
  · apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (by linarith [(digit_range a).1] : 0 ≤ digit a)]
    nlinarith [(digit_range a).2, abs_nonneg x.2]
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 5)]
    linarith

/-- Counting by word length proves absolute convergence for every finite alphabet. -/
theorem summable_pow_length (r : ℝ) (hr : 0 ≤ r)
    (hcontract : (4 : ℝ) * r < 1) :
    Summable (fun w : Word => r ^ w.length) := by
  let e : (Σ n : ℕ, List.Vector (Fin 4) n) ≃ Word :=
    { toFun := fun p => p.2.1
      invFun := fun w => ⟨w.length, ⟨w, rfl⟩⟩
      left_inv := by rintro ⟨n, w, hw⟩; cases hw; rfl
      right_inv := by intro w; rfl }
  have hnonneg : ∀ p : (Σ n : ℕ, List.Vector (Fin 4) n), 0 ≤ r ^ p.1 :=
    fun p => pow_nonneg hr _
  have hsum : Summable (fun p : (Σ n : ℕ, List.Vector (Fin 4) n) => r ^ p.1) := by
    apply (summable_sigma_of_nonneg hnonneg).2
    refine ⟨fun n => Summable.of_finite, ?_⟩
    have hg := summable_geometric_of_lt_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hr) hcontract
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, card_vector,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow] using hg
  apply e.summable_iff.mp
  change Summable (fun p : (Σ n : ℕ, List.Vector (Fin 4) n) => r ^ p.2.1.length)
  simpa only [List.Vector.length_val] using hsum

def wordDecomposition : Unit ⊕ (Fin 4 × Word) ≃ Word where
  toFun
    | .inl _ => []
    | .inr p => p.1 :: p.2
  invFun
    | [] => .inl ()
    | a :: w => .inr (a, w)
  left_inv := by rintro (⟨⟩ | ⟨a,w⟩) <;> rfl
  right_inv := by intro w; cases w <;> rfl

/-- Splitting the full free monoid into the empty word and the first-letter
classes, with absolute convergence explicitly supplied. -/
theorem tsum_words (f : Word → ℝ) (hf : Summable f) :
    (∑' w, f w) = f [] + ∑ a : Fin 4, ∑' w, f (a :: w) := by
  have h := wordDecomposition.summable_iff.mpr hf
  have hleft := h.comp_injective Sum.inl_injective
  have hright := h.comp_injective Sum.inr_injective
  change Summable (fun _ : Unit => f []) at hleft
  change Summable (fun p : Fin 4 × Word => f (p.1 :: p.2)) at hright
  calc
    (∑' w, f w) = ∑' x : Unit ⊕ (Fin 4 × Word), f (wordDecomposition x) :=
      (wordDecomposition.tsum_eq f).symm
    _ = (∑' _ : Unit, f []) + ∑' p : Fin 4 × Word, f (p.1 :: p.2) :=
      hleft.tsum_sum hright
    _ = f [] + ∑ a : Fin 4, ∑' w, f (a :: w) := by
      rw [hright.tsum_prod]
      simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]

theorem summable_mass (e : Program) (j : State) :
    Summable (fun w => |(mass e w j : ℝ)|) := by
  have hρ : 0 ≤ (rho e : ℝ) := by exact_mod_cast (rho_pos e).le
  have hρ' : (rho e : ℝ) ≤ 1/2000 := by
    have h : (rho e : ℝ) ≤ ((1/2000 : ℚ) : ℝ) := Rat.cast_le.mpr (rho_le e)
    simpa using h
  have h := (summable_pow_length (rho e) hρ (by linarith)).mul_right (bound : ℝ)
  apply h.of_nonneg_of_le (fun _ => abs_nonneg _)
  intro w
  exact_mod_cast mass_bound e w j

end HeineShephard.Arithmetic.Six
