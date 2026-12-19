module

public import HeineShephard.Arithmetic.General.VirtualRelation

/-! # Linear systems for the widths of the signed states -/

@[expose] public section
noncomputable section
open MixedVolume MixedVolume.RationalSystems

namespace HeineShephard.Arithmetic.General.Virtual

variable {s m : ℕ}

theorem heightQ_eq (e : Program s m) [Proper e] (i : State m) :
    (heightQ e i : ℝ) = ht (states e i) := by
  apply solve_state (heightMatrix e) (source e) (fun i => ht (states e i)) (heightMatrix_bound e) _ i
  intro j
  have h := states_recurrence e j yAxis
  have h₁ (a : Letter s) (k : State m) :
      breadth (states e k) (yAxis.comp (branch a)) = q s * ht (states e k) := by
    rw [← breadth_map]
    exact image_height a _
  change ht (states e j) = _ at h
  simp only [h₁, yAxis_apply, dir, abs_one, mul_one] at h
  rw [h]
  simp only [heightMatrix, Matrix.of_apply, Rat.cast_mul, qQ_cast, mul_assoc,
    ← Finset.mul_sum, momentMatrix_action]
  simp only [Finset.mul_sum, mul_left_comm (q s)]

theorem momentQ_eq (e : Program s m) [Proper e] (i : State m) :
    (momentQ e i : ℝ) = M s (states e i) := by
  apply solve_state (momentMatrix e) (momentSource e) (fun i => M s (states e i))
    (moment_bound e) _ i
  intro j
  have h := states_recurrence e j (normal (0 : Letter s))
  have h' := states_recurrence e j yAxis
  have hm (a : Letter s) (k : State m) :
      (breadth (states e k) ((normal (0 : Letter s)).comp (branch a)) +
       breadth (states e k) (yAxis.comp (branch a))) / r s =
      M s (states e k) + digit a * ht (states e k) := by
    rw [← breadth_map, ← breadth_map]
    exact moment_image (states_cone e _) _
  rw [momentMatrix_action]
  simp only [momentSource, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, rQ_cast, Rat.cast_sum,
    Rat.cast_mul, number_cast, heightQ_eq e]
  change (breadth (states e j) (normal (0 : Letter s)) + breadth (states e j) yAxis) / r s = _
  rw [h,h', add_add_add_comm, add_div]
  simp only [← Finset.sum_add_distrib, Finset.sum_div, ← mul_add, mul_div_assoc, hm]
  simp only [yAxis_apply, dir, normal_apply, digit_first, seed_normal, mul_add,
    Finset.sum_add_distrib]
  norm_num
  ring

theorem widthOutside_eq {e : Program s m} (a b : Letter s) (j : State m)
    {K : V} (hK : Cone s K) (hh : (heightQ e j : ℝ) = ht K)
    (hm : (momentQ e j : ℝ) = M s K) :
    W (image b K) a = (widthOutside e a b j : ℝ) +
      if a = b then W K a else 0 := by
  rcases lt_trichotomy a b with hab|hab|hab
  · simp only [widthOutside, ite_eq_right hab.ne, ite_eq_left hab, Rat.cast_mul,
      Rat.cast_add, Rat.cast_sub, rQ_cast, qQ_cast, number_cast,
      hh, hm, W_image_lt hab hK, one_mul, add_zero]
  · subst b
    simp [widthOutside, W_image_eq]
  · simp only [widthOutside, ite_eq_right hab.ne', ite_eq_right (not_lt.mpr hab.le),
      Rat.cast_mul, Rat.cast_neg, Rat.cast_one, Rat.cast_add, Rat.cast_sub,
      rQ_cast, qQ_cast, number_cast, hh, hm, W_image_gt hab hK]
    ring

theorem widthQ_eq (e : Program s m) [Proper e] (a : Letter s) (i : State m) :
    (widthQ e a i : ℝ) = W (states e i) a := by
  apply solve_state (s := s) (widthMatrix e a) (widthSource e a) (fun j => W (states e j) a)
    (fun j k => (coeff_real_bound e a j k).trans (le_mul_of_one_le_left
      (delta_real _ _).le (one_le_mul_of_one_le_of_one_le
        (by linarith [r_ge s]) (q_ge s)))) _ i
  intro j
  have h := states_recurrence e j (normal a)
  have h₁ (b : Letter s) (k : State m) :
      breadth (states e k) ((normal a).comp (branch b)) = (widthOutside e a b k : ℝ) +
        if a = b then W (states e k) a else 0 := by
    rw [← breadth_map]
    exact widthOutside_eq a b k (states_cone e k) (heightQ_eq e k) (momentQ_eq e k)
  have h₂ : |normal a (dir ([] : Word s))| = |2-digit a| := (seed_breadth (s := s) _).symm.trans (seed_width a)
  change W (states e j) a = _ at h
  simp only [h₁,h₂] at h
  rw [h]
  simp only [widthSource, Rat.cast_add, Rat.cast_mul, Rat.cast_abs, Rat.cast_sub,
    Rat.cast_ofNat, number_cast, Rat.cast_sum, widthMatrix, Matrix.of_apply,
    mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, ← Finset.ite_sum_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_assoc]

theorem widthImage_eq {e : Program s m} (a b : Letter s) (j : State m)
    {K : V} (hK : Cone s K) (hh : (heightQ e j : ℝ) = ht K)
    (hm : (momentQ e j : ℝ) = M s K) (hw : (widthQ e a j : ℝ) = W K a) :
    (widthImage e a b j : ℝ) = W (image b K) a := by
  rw [widthOutside_eq a b j hK hh hm, widthImage, Rat.cast_add]
  split <;> simp [hw]

/-- All data here have degree one in the planar state. -/
structure LinearData (e : Program s m) (Z : State m → V) : Prop where
  cone : ∀ i, Cone s (Z i)
  h : ∀ i, (heightQ e i : ℝ) = ht (Z i)
  moment : ∀ i, (momentQ e i : ℝ) = M s (Z i)
  w : ∀ a i, (widthQ e a i : ℝ) = W (Z i) a

theorem states_linear (e : Program s m) [Proper e] : LinearData e (states e) :=
  ⟨states_cone e, heightQ_eq e, momentQ_eq e, widthQ_eq e⟩

end HeineShephard.Arithmetic.General.Virtual
