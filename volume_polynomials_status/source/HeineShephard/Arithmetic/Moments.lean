module

public import HeineShephard.Arithmetic.States
public import HeineShephard.Arithmetic.RationalSystems

/-!
# Computing heights and horizontal displacements exactly

The height vector and the first horizontal moments satisfy successive
six-dimensional inhomogeneous linear systems. Both matrices contract in
the maximum norm. The output is expressed by rational determinants,
uniformly primitive recursive in the machine code.
-/

@[expose] public section
noncomputable section

open MatrixMortality.Undecidability MixedVolume MixedVolume.RationalSystems
open MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic.Six

def number (a : Letter) : ℚ := a.val + 1

@[simp] theorem number_cast (a : Letter) : (number a : ℝ) = digit a := by
  simp [number, digit]

theorem solve6 (A : Trans) (b : Row) (x : State → ℝ)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ 1/10)
    (hx : ∀ i, x i = (b i : ℝ) + ∑ j, (A i j : ℝ) * x j)
    (i : State) : (rationalSolution A b i : ℝ) = x i := by
  have hrow (j : State) : (∑ k, |(A j k : ℝ)|) ≤ 6/10 := by
    apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun k _ => hA j k))
    simp
    norm_num
  exact (congrFun (real_solution_is_rational A b (6/10) (by norm_num) (by norm_num)
    hrow x (funext hx)) i).symm

def momentMatrix (e : Program) : Trans :=
  Matrix.of fun i j => ∑ a, coeff e a i j

def heightMatrix (e : Program) : Trans :=
  Matrix.of fun i j => 5 * momentMatrix e i j

def heightQ (e : Program) : Row := rationalSolution (heightMatrix e) (source e)

def momentSource (e : Program) (i : State) : ℚ :=
  source e i / 2 + ∑ a, ∑ j, coeff e a i j * (number a * heightQ e j)

def momentQ (e : Program) : Row := rationalSolution (momentMatrix e) (momentSource e)

theorem momentMatrix_primrec (i j : State) :
    RationalPrimrec (fun e => momentMatrix e i j) :=
  finite_sum fun a => coeff_primrec a i j

theorem heightMatrix_primrec (i j : State) :
    RationalPrimrec (fun e => heightMatrix e i j) :=
  (const _).mul (momentMatrix_primrec i j)

theorem heightQ_primrec (i : State) : RationalPrimrec (fun e => heightQ e i) :=
  RationalPrimrec.rationalSolution heightMatrix_primrec source_primrec i

theorem momentSource_primrec (i : State) :
    RationalPrimrec (fun e => momentSource e i) :=
  ((source_primrec i).div (const _)).add (finite_sum fun a => finite_sum fun j =>
    (coeff_primrec a i j).mul ((const _).mul (heightQ_primrec j)))

theorem momentQ_primrec (i : State) : RationalPrimrec (fun e => momentQ e i) :=
  RationalPrimrec.rationalSolution momentMatrix_primrec momentSource_primrec i

theorem momentMatrix_bound (e : Program) (i j : State) :
    |(momentMatrix e i j : ℝ)| ≤ 1/100 := by
  simp only [momentMatrix, Matrix.of_apply, Rat.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun a _ => coeff_real_bound e a i j))
  norm_num [Letter]

theorem heightMatrix_bound (e : Program) (i j : State) :
    |(heightMatrix e i j : ℝ)| ≤ 1/10 := by
  simp only [heightMatrix, Matrix.of_apply, Rat.cast_mul, Rat.cast_ofNat, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<5)]
  linarith [momentMatrix_bound e i j]

theorem momentMatrix_action (e : Program) (i : State) (x : State → ℝ) :
    (∑ j, (momentMatrix e i j : ℝ) * x j) = ∑ a, ∑ j, (coeff e a i j : ℝ) * x j := by
  simp only [momentMatrix, Matrix.of_apply, Rat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem heightQ_eq {e : Program} (he : ¬ CodeHalts e) (i : State) :
    (heightQ e i : ℝ) = ht (states e i) := by
  apply solve6 (heightMatrix e) (source e) (fun i => ht (states e i)) (heightMatrix_bound e) _ i
  intro j
  have h := states_recurrence he j yAxis
  have h₁ (a : Letter) (k : State) :
      breadth (states e k) (yAxis.comp (branch a)) = 5 * ht (states e k) := by
    rw [← breadth_map]
    exact ht_image a _
  change ht (states e j) = _ at h
  simp only [h₁, yAxis_apply, dir, abs_one, mul_one] at h
  rw [h]
  simp only [heightMatrix, Matrix.of_apply, Rat.cast_mul, Rat.cast_ofNat, mul_assoc,
    ← Finset.mul_sum, momentMatrix_action]
  simp only [Finset.mul_sum, mul_left_comm (5:ℝ)]

theorem momentQ_eq {e : Program} (he : ¬ CodeHalts e) (i : State) :
    (momentQ e i : ℝ) = M (states e i) := by
  apply solve6 (momentMatrix e) (momentSource e) (fun i => M (states e i))
    (fun j k => by linarith [momentMatrix_bound e j k]) _ i
  intro j
  have h := states_recurrence he j (normal 0)
  have h' := states_recurrence he j yAxis
  have hm (a : Letter) (k : State) :
      (breadth (states e k) ((normal 0).comp (branch a)) +
       breadth (states e k) (yAxis.comp (branch a))) / 4 =
      M (states e k) + digit a * ht (states e k) := by
    rw [← breadth_map, ← breadth_map]
    exact moment_image (states_cone he _) _
  rw [momentMatrix_action]
  simp only [momentSource, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_sum,
    Rat.cast_mul, number_cast, heightQ_eq he]
  change (breadth (states e j) (normal 0) + breadth (states e j) yAxis) / 4 = _
  dsimp only at h h'
  rw [h,h', add_add_add_comm, add_div]
  simp only [← Finset.sum_add_distrib, Finset.sum_div, ← mul_add, mul_div_assoc, hm]
  simp only [yAxis_apply, dir, normal_apply, digit_first, slope_empty, mul_add,
    Finset.sum_add_distrib]
  norm_num
  ring

end HeineShephard.Arithmetic.Six
