module

public import HeineShephard.Arithmetic.General.Directions

/-!
# The finite sign test in §6.1

To test A + B tᵤ + C tᵥ, clear denominators and store the changing
constant coefficient. It is enough to keep |B| + |C| + 1 in either
direction. Padding with a 2 is valid precisely at the empty word.
-/

@[expose] public section
noncomputable section
open HeineShephard.Arithmetic.General

namespace HeineShephard.Sign

variable {s : ℕ}

abbrev Tape (s : ℕ) := Option (Letter s)

def push (a : Tape s) (w : Word s) : Word s := a.elim w (· :: w)
def mark (a : Tape s) : ℤ := (a.getD 1).val + (1 : ℤ)

theorem push_slope (a : Tape s) (w : Word s) (h : a = none → w = []) :
    slope (push a w) = ((mark a : ℝ) + slope w) / q s := by
  cases a with
  | some i => simp [push,mark,slope_cons,digit]
  | none =>
    obtain rfl := h rfl
    have hm : (mark (none : Tape s) : ℝ) = digit (1 : Letter s) := by norm_num [mark,digit]
    rw [hm, ← slope_cons]
    exact slope_second.symm

def sign (x : ℝ) : ℚ := if x < 0 then -1 else 1

theorem sign_abs (x : ℝ) : |(sign x : ℝ)| = 1 := by
  unfold sign
  split <;> norm_num

theorem sign_times (x : ℝ) : (sign x : ℝ) * x = |x| := by
  unfold sign
  split
  · rename_i h
    simp [abs_of_neg h]
  · rename_i h
    simp [abs_of_nonneg (le_of_not_gt h)]

variable (B C : ℤ)

def height : ℤ := |B| + |C| + 1
abbrev Register := Set.Icc (-(height B C)) (height B C)

def clip (A : ℤ) : Register B C :=
  ⟨max (-(height B C)) (min (height B C) A), le_max_left _ _,
    max_le (neg_le_self (by unfold height; positivity)) (min_le_left _ _)⟩

def query (A : ℤ) (u v : Word s) : ℝ := (A : ℝ) + B * slope u + C * slope v

theorem small_tail (u v : Word s) :
    |(B : ℝ) * slope u + C * slope v| < (height B C : ℝ) := by
  have bd (z : ℤ) (w : Word s) : |(z : ℝ) * slope w| ≤ |(z : ℝ)| := by
    rw [abs_mul, abs_of_nonneg (le_trans (one_div_pos.mpr (r_pos s)).le (slope_bounds w).1)]
    exact mul_le_of_le_one_right (abs_nonneg _) (slope_bounds w).2
  apply lt_of_le_of_lt (abs_add_le _ _)
  apply lt_of_le_of_lt (add_le_add (bd B u) (bd C v))
  simp [height]

theorem clip_correct (A : ℤ) (u v : Word s) :
    sign (query B C (clip B C A) u v) = sign (query B C A u v) := by
  have ht := abs_lt.mp (small_tail B C u v)
  unfold sign query
  by_cases h : A < -(height B C)
  · have h' : (A : ℝ) < -(height B C : ℝ) := by exact_mod_cast h
    have he : (clip B C A : ℤ) = -height B C :=
      max_eq_left ((min_le_right _ _).trans h.le)
    rw [he, Int.cast_neg, ite_eq_left (by linarith), ite_eq_left (by linarith)]
  by_cases k : height B C < A
  · have k' : (height B C : ℝ) < A := by exact_mod_cast k
    have he : (clip B C A : ℤ) = height B C := by
      simp [clip, min_eq_left k.le, max_eq_right
        (neg_le_self (by unfold height; positivity : 0 ≤ height B C))]
    rw [he, ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have he : (clip B C A : ℤ) = A := by
    simp [clip, min_eq_right (le_of_not_gt k), max_eq_right (le_of_not_gt h)]
  rw [he]

def advance (h : Register B C) (a b : Tape s) : Register B C :=
  clip B C (((s : ℤ) + 4) * h.val + B * mark a + C * mark b)

/-- The machine state after one padded letter has the same answer
on the remaining suffixes. -/
theorem advance_correct (h : Register B C) (a b : Tape s) (u v : Word s)
    (hu : a = none → u = []) (hv : b = none → v = []) :
    sign (query B C h (push a u) (push b v)) =
      sign (query B C (advance B C h a b) u v) := by
  rw [advance, clip_correct, query, push_slope a u hu, push_slope b v hv, query]
  have hq : (s : ℝ) + 4 = q s := by unfold q r; ring
  push_cast
  rw [hq]
  unfold sign
  congr 1
  apply propext
  rw [← mul_lt_mul_iff_right₀ (q_pos s), mul_zero]
  have := q_pos s
  field_simp
  constructor <;> intro ht <;> linarith

/-- The output uses only the sign of an explicitly specified rational. -/
def finish (s : ℕ) (h : Register B C) : ℚ :=
  if (h.val : ℚ) + ((B : ℚ) + C) * (2 / rQ s) < 0 then -1 else 1

theorem finish_correct (h : Register B C) :
    sign (query B C h ([] : Word s) []) = finish B C s h := by
  unfold sign query finish
  congr 1
  apply propext
  rw [slope_empty, add_assoc, ← add_mul]
  rw [← Rat.cast_lt (K := ℝ)]
  simp

end HeineShephard.Sign
