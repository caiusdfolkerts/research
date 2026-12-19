module

public import HeineShephard.Sign.Resolvent

/-!
# The two coordinates of a stochastic word

For a word w, use the row pP_{rev(w)}. The first coordinate records
r ρ^|w| times its j-th entry. The second multiplies this by the slope.
The rational update is Pₐᵀ tensored with Tₐ, with coordinates ordered as
(vertical, horizontal). The word-independent end vector is (r, 2).
-/

@[expose] public section
noncomputable section
open HeineShephard.Arithmetic.General
open Matrix

namespace HeineShephard.Sign

structure Source (s m : ℕ) where
  input : Program s m
  stochastic : Stochastic input
  rate : ℚ
  positive : 0 < rate
  small : r s * ((m : ℝ) + 2) * (rate : ℝ) ≤ 1 / 4

namespace Source

variable {s m : ℕ} (D : Source s m)

theorem rate_pos : 0 < (D.rate : ℝ) := Rat.cast_pos.mpr D.positive

theorem contract : r s * (D.rate : ℝ) < 1 := by
  have h := mul_le_mul_of_nonneg_right
    (show (1:ℝ) ≤ (m:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) m])
    (mul_pos (r_pos s) D.rate_pos).le
  linarith [D.small]

theorem prob_bounds (w : Word s) (i : State m) :
    0 ≤ prob D.input w i ∧ prob D.input w i ≤ 1 := by
  have h : ∀ j, 0 ≤ prob D.input w j := by
    induction w with
    | nil => rw [prob_nil]; exact D.stochastic.nonneg
    | cons a w ih =>
      rw [prob_cons]
      exact fun j => Finset.sum_nonneg fun k _ =>
        mul_nonneg (ih k) (D.stochastic.positive a k j).le
  exact ⟨h i, (Finset.single_le_sum (f := prob D.input w)
    (fun j _ => h j) (Finset.mem_univ i)).trans (sum_prob _ D.stochastic w.reverse).le⟩

theorem trans_le (a : Letter s) (i j : State m) :
    Arithmetic.General.transition D.input a i j ≤ 1 := by
  exact (Finset.single_le_sum (f := Arithmetic.General.transition D.input a i)
    (fun k _ => (D.stochastic.positive a i k).le) (Finset.mem_univ j)).trans
    (D.stochastic.rows a i).le

def mass (i : State m) (w : Word s) : ℝ :=
  r s * (D.rate : ℝ) ^ w.length * (prob D.input w i : ℝ)

def vector (i : State m × Bool) (w : Word s) : ℝ :=
  D.mass i.1 w * if i.2 then slope w else 1

def start (i : State m × Bool) : ℚ :=
  initial D.input i.1 * if i.2 then 2 else rQ s

theorem origin (i : State m × Bool) : D.vector i [] = D.start i := by
  rcases i with ⟨i,_ | _⟩ <;> simp [start,vector,mass]
  · ring
  · have := r_pos s
    field_simp

theorem estimate (i : State m × Bool) (w : Word s) : ‖D.vector i w‖ ≤ r s * (D.rate : ℝ) ^ w.length := by
  have h : (prob D.input w i.1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Rat.cast_nonneg.mpr (D.prob_bounds w _).1, by exact_mod_cast (D.prob_bounds w i.1).2⟩
  have hi : (if i.2 then slope w else 1) ∈ Set.Icc (0 : ℝ) 1 := by
    split
    · exact ⟨(one_div_pos.mpr (r_pos s)).le.trans (slope_bounds w).1,(slope_bounds w).2⟩
    · exact ⟨zero_le_one,le_rfl⟩
  have hp := (mul_pos (r_pos s) (pow_pos D.rate_pos w.length)).le
  rw [Real.norm_eq_abs,vector,mass,abs_of_nonneg (mul_nonneg (mul_nonneg hp h.1) hi.1)]
  exact (mul_le_of_le_one_right (mul_nonneg hp h.1) hi.2).trans
    (mul_le_of_le_one_right hp h.2)

theorem summable (i : State m × Bool) : Summable (D.vector i) :=
  ((summable_pow_length _ D.rate_pos.le D.contract).mul_left (r s)).of_norm_bounded (D.estimate i)

def slopeStep (a : Letter s) (x y : Bool) : ℚ :=
  if x then (if y then 1 else (a.val : ℚ) + 1) / qQ s else if y then 0 else 1

def matrix (a : Letter s) : Matrix (State m × Bool) (State m × Bool) ℚ :=
  Matrix.of fun i j => Arithmetic.General.transition D.input a j.1 i.1 * D.rate *
    slopeStep a i.2 j.2

theorem row_cost (a : Letter s) (i : State m × Bool) (j : State m) :
    ∑ y, |(D.matrix a i (j, y) : ℝ)| ≤ (D.rate : ℝ) := by
  let t := (Arithmetic.General.transition D.input a j i.1 : ℝ)
  have ht : 0 < t := Rat.cast_pos.mpr (D.stochastic.positive _ _ _)
  have hu : t ≤ 1 := by unfold t; exact_mod_cast D.trans_le a j i.1
  have ht' : t * (D.rate : ℝ) ≤ D.rate := mul_le_of_le_one_left D.rate_pos.le hu
  have hq := q_pos s
  have hd : 0 < (a.val : ℝ) + 1 := by positivity
  have hm := mul_pos ht D.rate_pos
  rw [Fintype.sum_bool]
  cases hi : i.2
  · simpa [matrix,slopeStep,hi,abs_of_pos (show 0 <
      (Arithmetic.General.transition D.input a j i.1 : ℝ) * D.rate from hm)] using ht'
  · simp only [matrix,of_apply,slopeStep,hi,ite_true,Bool.false_eq_true,ite_false,
      Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,qQ_cast]
    rw [abs_of_pos (mul_pos hm (one_div_pos.mpr hq)),abs_of_pos (mul_pos hm (div_pos hd hq)),
      ← mul_add, ← add_div]
    refine (mul_le_of_le_one_right hm.le ?_).trans ht'
    apply (div_le_iff₀ hq).mpr
    unfold q
    linarith [show (a.val : ℝ) + 1 ≤ r s from (digit_range a).2]

theorem budget (i : State m × Bool) :
    ∑ a, ∑ j, |(D.matrix a i j : ℝ)| ≤ 1 / 4 := by
  simp only [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => D.row_cost a i j).trans ?_
  simpa [Finset.sum_const, State, Letter, r, mul_assoc] using D.small

end Source
end HeineShephard.Sign
