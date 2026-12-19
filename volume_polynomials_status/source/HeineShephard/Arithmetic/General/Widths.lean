module

public import HeineShephard.Arithmetic.General.Moments

/-! # The width equations for every reference, including the fixed seed -/

@[expose] public section
noncomputable section
open MixedVolume MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic.General

variable {s m : ℕ}

def widthOutside (e : Program s m) (a b : Letter s) (j : State m) : ℚ :=
  if a = b then 0 else
    (if a < b then 1 else -1) *
      (rQ s * momentQ e j + (rQ s * number b - qQ s * number a) * heightQ e j)

def widthMatrix (e : Program s m) (a : Letter s) : Trans m := Matrix.of (coeff e a)

def widthSource (e : Program s m) (a : Letter s) (i : State m) : ℚ :=
  source e i * |2 - number a| +
    ∑ b, ∑ j, coeff e b i j * widthOutside e a b j

def widthQ (e : Program s m) (a : Letter s) : Row m :=
  RationalSystems.rationalSolution (widthMatrix e a) (widthSource e a)

def widthImage (e : Program s m) (a b : Letter s) (j : State m) : ℚ :=
  widthOutside e a b j + if a = b then widthQ e a j else 0

theorem widthOutside_primrec (a b : Letter s) (j : State m) :
    RationalPrimrec (fun e : Program s m => widthOutside e a b j) := by
  by_cases hab : a = b
  · simp only [widthOutside, ite_eq_left hab]
    exact const _
  · simp only [widthOutside, ite_eq_right hab]
    exact (const _).mul (((const _).mul (momentQ_primrec j)).add
      ((const _).mul (heightQ_primrec j)))

theorem widthSource_primrec (a : Letter s) (i : State m) :
    RationalPrimrec (fun e : Program s m => widthSource e a i) :=
  ((source_primrec i).mul (const _)).add (finite_sum fun b => finite_sum fun j =>
    (coeff_primrec b i j).mul (widthOutside_primrec a b j))

theorem widthQ_primrec (a : Letter s) (i : State m) :
    RationalPrimrec (fun e : Program s m => widthQ e a i) :=
  RationalPrimrec.rationalSolution (M := fun e : Program s m => widthMatrix e a) (coeff_primrec a)
    (widthSource_primrec a) i

theorem widthImage_primrec (a b : Letter s) (i : State m) :
    RationalPrimrec (fun e : Program s m => widthImage e a b i) := by
  apply (widthOutside_primrec a b i).add
  by_cases h : a = b
  · simp only [ite_eq_left h]
    exact widthQ_primrec a i
  · simp only [ite_eq_right h]
    exact const _

theorem widthOutside_eq {e : Program s m} (a b : Letter s) (j : State m)
    {K : K2} (hK : Cone s K) (hh : (heightQ e j : ℝ) = ht K)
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

theorem widthQ_eq {e : Program s m} [Proper e] (he : Empty e) (a : Letter s) (i : State m) :
    (widthQ e a i : ℝ) = W (states e i) a := by
  apply solve_state (s := s) (widthMatrix e a) (widthSource e a) (fun j => W (states e j) a)
    (fun j k => (coeff_real_bound e a j k).trans (le_mul_of_one_le_left
      (delta_real _ _).le (one_le_mul_of_one_le_of_one_le
        (by linarith [r_ge s]) (q_ge s)))) _ i
  intro j
  have h := states_recurrence he j (normal a)
  have h₁ (b : Letter s) (k : State m) :
      breadth (states e k) ((normal a).comp (branch b)) = (widthOutside e a b k : ℝ) +
        if a = b then W (states e k) a else 0 := by
    rw [← breadth_map]
    exact widthOutside_eq a b k (states_cone he k) (heightQ_eq he k) (momentQ_eq he k)
  have h₂ : |normal a (dir ([] : Word s))| = |2-digit a| := (seed_breadth (s := s) _).symm.trans (seed_width a)
  change W (states e j) a = _ at h
  simp only [h₁,h₂] at h
  rw [h]
  simp only [widthSource, Rat.cast_add, Rat.cast_mul, Rat.cast_abs, Rat.cast_sub,
    Rat.cast_ofNat, number_cast, Rat.cast_sum, widthMatrix, Matrix.of_apply,
    mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, ← Finset.ite_sum_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_assoc]

theorem widthImage_eq {e : Program s m} (a b : Letter s) (j : State m)
    {K : K2} (hK : Cone s K) (hh : (heightQ e j : ℝ) = ht K)
    (hm : (momentQ e j : ℝ) = M s K) (hw : (widthQ e a j : ℝ) = W K a) :
    (widthImage e a b j : ℝ) = W (image b K) a := by
  rw [widthOutside_eq a b j hK hh hm, widthImage, Rat.cast_add]
  split <;> simp [hw]

end HeineShephard.Arithmetic.General
