module

public import HeineShephard.Arithmetic.General.States

/-! # Height and horizontal displacement from two rational linear systems -/

@[expose] public section
noncomputable section
open MixedVolume MixedVolume.RationalSystems
open MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic.General

variable {s m : ℕ}

def number (a : Letter s) : ℚ := a.val + 1

@[simp] theorem number_cast (a : Letter s) : (number a : ℝ) = digit a := by
  simp [number, digit]

theorem solve_state (A : Trans m) (b : Row m) (x : State m → ℝ)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ r s * q s * (delta s m : ℝ))
    (hx : ∀ i, x i = (b i : ℝ) + ∑ j, (A i j : ℝ) * x j)
    (i : State m) : (rationalSolution A b i : ℝ) = x i := by
  have hrow (j : State m) : (∑ k, |(A j k : ℝ)|) ≤ 1/4 := by
    apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun k _ => hA j k))
    simp only [Finset.sum_const, Finset.card_univ, State, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_ofNat]
    rw [← contraction s m]
    exact le_of_eq (by ring)
  exact (congrFun (real_solution_is_rational A b (1/4) (by norm_num) (by norm_num)
    hrow x (funext hx)) i).symm

def momentMatrix (e : Program s m) : Trans m :=
  Matrix.of fun i j => ∑ a, coeff e a i j

def heightMatrix (e : Program s m) : Trans m :=
  Matrix.of fun i j => qQ s * momentMatrix e i j

def heightQ (e : Program s m) : Row m := rationalSolution (heightMatrix e) (source e)

def momentSource (e : Program s m) (i : State m) : ℚ :=
  source e i * (2 / rQ s) + ∑ a, ∑ j, coeff e a i j * (number a * heightQ e j)

def momentQ (e : Program s m) : Row m := rationalSolution (momentMatrix e) (momentSource e)

theorem momentMatrix_primrec (i j : State m) :
    RationalPrimrec (fun e : Program s m => momentMatrix e i j) :=
  finite_sum fun a => coeff_primrec a i j

theorem heightMatrix_primrec (i j : State m) :
    RationalPrimrec (fun e : Program s m => heightMatrix e i j) :=
  (const _).mul (momentMatrix_primrec i j)

theorem heightQ_primrec (i : State m) : RationalPrimrec (fun e : Program s m => heightQ e i) :=
  RationalPrimrec.rationalSolution heightMatrix_primrec source_primrec i

theorem momentSource_primrec (i : State m) :
    RationalPrimrec (fun e : Program s m => momentSource e i) :=
  ((source_primrec i).mul (const _)).add (finite_sum fun a => finite_sum fun j =>
    (coeff_primrec a i j).mul ((const _).mul (heightQ_primrec j)))

theorem momentQ_primrec (i : State m) : RationalPrimrec (fun e : Program s m => momentQ e i) :=
  RationalPrimrec.rationalSolution momentMatrix_primrec momentSource_primrec i

theorem momentMatrix_bound (e : Program s m) (i j : State m) :
    |(momentMatrix e i j : ℝ)| ≤ r s * (delta s m : ℝ) := by
  simp only [momentMatrix, Matrix.of_apply, Rat.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun a _ => coeff_real_bound e a i j))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, r_card, le_refl]

theorem heightMatrix_bound (e : Program s m) (i j : State m) :
    |(heightMatrix e i j : ℝ)| ≤ r s * q s * (delta s m : ℝ) := by
  simp only [heightMatrix, Matrix.of_apply, Rat.cast_mul, qQ_cast, abs_mul, abs_of_pos (q_pos s)]
  linarith [mul_le_mul_of_nonneg_left (momentMatrix_bound e i j) (q_pos s).le]

theorem moment_bound (e : Program s m) (i j : State m) :
    |(momentMatrix e i j : ℝ)| ≤ r s * q s * (delta s m : ℝ) := by
  apply (momentMatrix_bound e i j).trans
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (r_pos s).le (q_ge s))
    (delta_real s m).le

theorem momentMatrix_action (e : Program s m) (i : State m) (x : State m → ℝ) :
    (∑ j, (momentMatrix e i j : ℝ) * x j) = ∑ a, ∑ j, (coeff e a i j : ℝ) * x j := by
  simp only [momentMatrix, Matrix.of_apply, Rat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem heightQ_eq {e : Program s m} [Proper e] (he : Empty e) (i : State m) :
    (heightQ e i : ℝ) = ht (states e i) := by
  apply solve_state (heightMatrix e) (source e) (fun i => ht (states e i)) (heightMatrix_bound e) _ i
  intro j
  have h := states_recurrence he j yAxis
  have h₁ (a : Letter s) (k : State m) :
      breadth (states e k) (yAxis.comp (branch a)) = q s * ht (states e k) := by
    rw [← breadth_map]
    exact ht_image a _
  change ht (states e j) = _ at h
  simp only [h₁, yAxis_apply, dir, abs_one, mul_one] at h
  rw [h]
  simp only [heightMatrix, Matrix.of_apply, Rat.cast_mul, qQ_cast, mul_assoc,
    ← Finset.mul_sum, momentMatrix_action]
  simp only [Finset.mul_sum, mul_left_comm (q s)]

theorem momentQ_eq {e : Program s m} [Proper e] (he : Empty e) (i : State m) :
    (momentQ e i : ℝ) = M s (states e i) := by
  apply solve_state (momentMatrix e) (momentSource e) (fun i => M s (states e i))
    (moment_bound e) _ i
  intro j
  have h := states_recurrence he j (normal (0 : Letter s))
  have h' := states_recurrence he j yAxis
  have hm (a : Letter s) (k : State m) :
      (breadth (states e k) ((normal (0 : Letter s)).comp (branch a)) +
       breadth (states e k) (yAxis.comp (branch a))) / r s =
      M s (states e k) + digit a * ht (states e k) := by
    rw [← breadth_map, ← breadth_map]
    exact moment_image (states_cone he _) _
  rw [momentMatrix_action]
  simp only [momentSource, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, rQ_cast, Rat.cast_sum,
    Rat.cast_mul, number_cast, heightQ_eq he]
  change (breadth (states e j) (normal (0 : Letter s)) + breadth (states e j) yAxis) / r s = _
  dsimp only at h h'
  rw [h,h', add_add_add_comm, add_div]
  simp only [← Finset.sum_add_distrib, Finset.sum_div, ← mul_add, mul_div_assoc, hm]
  simp only [yAxis_apply, dir, normal_apply, digit_first, seed_normal, mul_add,
    Finset.sum_add_distrib]
  norm_num
  ring

end HeineShephard.Arithmetic.General
