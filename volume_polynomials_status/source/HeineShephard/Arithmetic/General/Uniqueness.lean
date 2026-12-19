module

public import HeineShephard.Arithmetic.General.Series
public import HeineShephard.Arithmetic.Breadth

/-! # Contraction on directional widths -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology

namespace HeineShephard.Arithmetic.General

variable {s m : ℕ}

theorem series_even (e : Program s m) (j : State m) (l : Dual) :
    series e j (-l) = series e j l := by
  simp [series, term]

theorem states_breadth {e : Program s m} [Proper e] (he : Empty e) (j : State m) (l : Dual) :
    breadth (states e j) l = series e j l := by
  simp only [breadth, states_support he, series_even]
  ring

theorem states_recurrence {e : Program s m} [Proper e] (he : Empty e) :
    Recurrence e (fun j => breadth (states e j)) := by
  intro j l
  simp only [states_breadth he]
  exact series_recurrence e j l

theorem comp_branch_bound (l : Dual) (a : Letter s) :
    ‖l.comp (branch a)‖ ≤ q s * ‖l‖ := by
  rw [mul_comm]
  exact (l.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
    ((branch a).opNorm_le_bound (q_pos s).le (branch_norm a)) (norm_nonneg l))

theorem contract {e : Program s m} {f g : State m → Dual → ℝ}
    (hf : Recurrence e f) (hg : Recurrence e g)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ j l, |f j l - g j l| ≤ B * ‖l‖)
    (j : State m) (l : Dual) :
    |f j l - g j l| ≤ (1/2 * B) * ‖l‖ := by
  rw [hf j l, hg j l, add_sub_add_left_eq_sub]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a : Letter s, ∑ _i : State m, (delta s m : ℝ) * (B * (q s * ‖l‖)) := by
      apply Finset.sum_le_sum
      intro a _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (coeff_real_bound _ _ _ _)
        ((h _ _).trans (mul_le_mul_of_nonneg_left (comp_branch_bound l a) hb))
        (abs_nonneg _) (delta_real s m).le
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, State,
        Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
      calc
        _ = (r s * ((m:ℝ)+2) * ((delta s m : ℝ)*q s)) * B * ‖l‖ := by unfold r; ring
        _ ≤ _ := by rw [contraction]; linarith [mul_nonneg hb (norm_nonneg l)]

/-- Compactness supplies a linear growth bound, and the norm of the
difference halves on each iteration. -/
theorem recurrence_unique {e : Program s m} [Proper e] {Z : State m → Body2}
    (h : Recurrence e (fun j => breadth (Z j))) (j : State m) (l : Dual) :
    breadth (Z j) l = series e j l := by
  let b (i : State m) : ℝ := 2 * dist (Z i) 0 + (∑' w, |(mass e w i : ℝ)|)
  let B := ∑ i, b i
  have hb (i : State m) : 0 ≤ b i :=
    add_nonneg (by positivity) (tsum_nonneg fun _ => abs_nonneg _)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => hb i)
  have h₀ (i : State m) (r : Dual) :
      |breadth (Z i) r - series e i r| ≤ B * ‖r‖ := by
    have hi : b i ≤ B := Finset.single_le_sum (f := b) (fun u _ => hb u) (Finset.mem_univ i)
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (breadth_nonneg _ _)]
    apply (add_le_add (breadth_bound _ _) (series_bound _ _ _)).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
  have h₁ (n : ℕ) (i : State m) (r : Dual) :
      |breadth (Z i) r - series e i r| ≤ ((1/2)^n * B) * ‖r‖ := by
    induction n generalizing i r with
    | zero => simpa using h₀ i r
    | succ n ih =>
      rw [pow_succ', mul_assoc (1/2 : ℝ)]
      exact contract h (series_recurrence e) (by positivity) ih i r
  have hlim : Tendsto (fun n : ℕ => ((1/2)^n * B) * ‖l‖) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_const B).mul_const ‖l‖
  have ht := ge_of_tendsto hlim (Eventually.of_forall fun n => h₁ n j l)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ht (abs_nonneg _)))

end HeineShephard.Arithmetic.General
