module

public import HeineShephard.Arithmetic.General.Weights
public import HeineShephard.Arithmetic.SeriesSupport

/-! # Disjoint affine branches and convergence over all words -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace HeineShephard.Arithmetic.General

variable {s m : ℕ}

abbrev Plane := ℝ × ℝ
abbrev Body2 := ConvexBody Plane
abbrev Dual := Plane →L[ℝ] ℝ

def digit (a : Letter s) : ℝ := a.val + 1

theorem digit_range (a : Letter s) : 1 ≤ digit a ∧ digit a ≤ r s := by
  unfold digit r
  have h : (a.val : ℝ) ≤ s + 2 := by exact_mod_cast (show a.val ≤ s + 2 by omega)
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a.val]

theorem digit_gap {a b : Letter s} (h : a < b) : digit a + 1 ≤ digit b := by
  have h' : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast (show a.val + 1 ≤ b.val from h)
  unfold digit
  linarith

def last (s : ℕ) : Letter s := Fin.last (s+2)

@[simp] theorem digit_first : digit (0 : Letter s) = 1 := by norm_num [digit]
@[simp] theorem digit_second : digit (1 : Letter s) = 2 := by norm_num [digit]
@[simp] theorem digit_last (s : ℕ) : digit (last s) = r s := by
  simp [last,digit,r]
  ring

def slope : Word s → ℝ
  | [] => 2 / r s
  | a :: w => (digit a + slope w) / q s

@[simp] theorem slope_empty : slope ([] : Word s) = 2 / r s := rfl

theorem slope_cons (a : Letter s) (w : Word s) :
    slope (a :: w) = (digit a + slope w)/q s := rfl

theorem slope_bounds (w : Word s) : 1/r s ≤ slope w ∧ slope w ≤ 1 := by
  have hr := r_pos s
  have hq := q_pos s
  induction w with
  | nil =>
    rw [slope_empty,div_le_div_iff_of_pos_right hr,div_le_iff₀ hr]
    constructor <;> linarith [r_ge s]
  | cons a w ih =>
    rw [slope_cons,le_div_iff₀ hq,div_le_iff₀ hq,q]
    have he : (1/r s)*(r s+1) = 1 + 1/r s := by field_simp
    rw [he]
    constructor <;> linarith [ih.1, ih.2, (digit_range a).1, (digit_range a).2]

theorem slope_lt {a b : Letter s} (hab : a < b) (w v : Word s) :
    slope (a :: w) < slope (b :: v) := by
  rw [slope_cons,slope_cons,div_lt_div_iff_of_pos_right (q_pos s)]
  linarith [digit_gap hab, (slope_bounds w).2, (slope_bounds v).1,
    one_div_pos.mpr (r_pos s)]

theorem slope_cons_inj {a b : Letter s} {w v : Word s}
    (h : slope (a :: w) = slope (b :: v)) :
    a = b ∧ slope w = slope v := by
  have ha : a = b := le_antisymm
    (le_of_not_gt (fun h' => (slope_lt h' v w).ne h.symm))
    (le_of_not_gt (fun h' => (slope_lt h' w v).ne h))
  subst b
  rw [slope_cons, slope_cons, div_left_inj₀ (q_pos s).ne'] at h
  exact ⟨rfl, by linarith⟩

theorem reduced_tail {a : Letter s} {w : Word s} (h : reduced (a :: w)) : reduced w := by
  by_cases hw : w = []
  · subst w
    exact reduced_nil
  exact (reduced_cons _ _ hw).mp h

@[simp] theorem slope_second : slope ([1] : Word s) = slope ([] : Word s) := by
  rw [slope_cons, digit_second, slope_empty]
  have hr := r_pos s
  have hq := q_pos s
  field_simp
  unfold q
  ring

theorem reduced_empty {w : Word s} (hw : reduced w) (h : slope w = slope ([] : Word s)) :
    w = [] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨ha, ht⟩ := slope_cons_inj (h.trans slope_second.symm)
    subst a
    have h' := ih (reduced_tail hw) ht
    subst w
    simp at hw

theorem reduced_injective {w v : Word s} (hw : reduced w) (hv : reduced v)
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
def branch (a : Letter s) : Plane →L[ℝ] Plane where
  toFun x := (x.1 + digit a * x.2, q s * x.2)
  map_add' x y := by ext <;> simp [mul_add, add_assoc, add_left_comm]
  map_smul' r x := by ext <;> simp [mul_add, mul_left_comm]
  cont := by fun_prop

@[simp] theorem branch_apply (a : Letter s) (x : Plane) :
    branch a x = (x.1 + digit a * x.2, q s*x.2) := rfl

def dir (w : Word s) : Plane := (slope w, 1)

theorem dir_norm (w : Word s) : ‖dir w‖ = 1 := by
  change max ‖slope w‖ ‖(1 : ℝ)‖ = 1
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(slope_bounds w).1,one_div_pos.mpr (r_pos s)]),
    norm_one, max_eq_right (slope_bounds w).2]

theorem branch_dir (a : Letter s) (w : Word s) :
    branch a (dir w) = q s • dir (a :: w) := by
  have hq := q_pos s
  ext <;> simp [dir,slope_cons]
  field_simp
  ring

theorem branch_norm (a : Letter s) (x : Plane) :
    ‖branch a x‖ ≤ q s * ‖x‖ := by
  have hx : |x.1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_fst_le x
  have hy : |x.2| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_snd_le x
  rw [branch_apply, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  apply max_le
  · apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (by linarith [(digit_range a).1] : 0 ≤ digit a)]
    rw [q]
    nlinarith [(digit_range a).2, abs_nonneg x.2,
      mul_le_mul_of_nonneg_left hy (r_pos s).le]
  · rw [abs_mul, abs_of_pos (q_pos s)]
    exact mul_le_mul_of_nonneg_left hy (q_pos s).le

/-- Counting by word length proves absolute convergence for every finite alphabet. -/
theorem summable_pow_length (r : ℝ) (hr : 0 ≤ r)
    (hcontract : General.r s * r < 1) :
    Summable (fun w : Word s => r ^ w.length) := by
  let e : (Σ n : ℕ, List.Vector (Letter s) n) ≃ Word s :=
    { toFun := fun p => p.2.1
      invFun := fun w => ⟨w.length, ⟨w, rfl⟩⟩
      left_inv := by rintro ⟨n, w, hw⟩; cases hw; rfl
      right_inv := by intro w; rfl }
  have hnonneg : ∀ p : (Σ n : ℕ, List.Vector (Letter s) n), 0 ≤ r ^ p.1 :=
    fun p => pow_nonneg hr _
  have hsum : Summable (fun p : (Σ n : ℕ, List.Vector (Letter s) n) => r ^ p.1) := by
    apply (summable_sigma_of_nonneg hnonneg).2
    refine ⟨fun n => Summable.of_finite, ?_⟩
    have hg := summable_geometric_of_lt_one (mul_nonneg (r_pos s).le hr) hcontract
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, card_vector,
      nsmul_eq_mul, Nat.cast_pow, r_card, mul_pow] using hg
  apply e.summable_iff.mp
  change Summable (fun p : (Σ n : ℕ, List.Vector (Letter s) n) => r ^ p.2.1.length)
  simpa only [List.Vector.length_val] using hsum

def wordDecomposition : Unit ⊕ (Letter s × Word s) ≃ Word s where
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
theorem tsum_words (f : Word s → ℝ) (hf : Summable f) :
    (∑' w, f w) = f [] + ∑ a : Letter s, ∑' w, f (a :: w) := by
  have h := (wordDecomposition (s := s)).summable_iff.mpr hf
  have hleft := h.comp_injective Sum.inl_injective
  have hright := h.comp_injective Sum.inr_injective
  change Summable (fun _ : Unit => f []) at hleft
  change Summable (fun p : Letter s × Word s => f (p.1 :: p.2)) at hright
  calc
    (∑' w, f w) = ∑' x : Unit ⊕ (Letter s × Word s), f (wordDecomposition x) :=
      (wordDecomposition.tsum_eq f).symm
    _ = (∑' _ : Unit, f []) + ∑' p : Letter s × Word s, f (p.1 :: p.2) :=
      hleft.tsum_sum hright
    _ = f [] + ∑ a : Letter s, ∑' w, f (a :: w) := by
      rw [hright.tsum_prod]
      simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]

theorem summable_mass (e : Program s m) [Proper e] (j : State m) :
    Summable (fun w => |(mass e w j : ℝ)|) := by
  have hρ : 0 ≤ (rho e : ℝ) := by exact_mod_cast (rho_pos e).le
  have h := (summable_pow_length (rho e) hρ (rho_contract e)).mul_right (bound e : ℝ)
  apply h.of_nonneg_of_le (fun _ => abs_nonneg _)
  intro w
  exact_mod_cast mass_bound e w j

end HeineShephard.Arithmetic.General
