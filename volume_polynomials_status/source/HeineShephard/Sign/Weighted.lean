module

public import HeineShephard.Sign.Counter
public import HeineShephard.Arithmetic.RationalSystems

/-!
# Rational word representations with padding

An index may track both an automaton state and one coordinate of the
slope vector. A Boolean flag prevents a return to real letters after
the end of the word. The distribution of a padded letter is supported
at just one suffix, the empty word.
-/

@[expose] public section
noncomputable section
open HeineShephard.Arithmetic.General
open Matrix

namespace HeineShephard.Sign

variable {s : ℕ} {ι : Type} [Fintype ι]

structure Weights (s : ℕ) (ι : Type) [Fintype ι] where
  weight : ι → Word s → ℝ
  endVec : ι → ℚ
  step : Letter s → Matrix ι ι ℚ
  base : ∀ i, weight i [] = (endVec i : ℝ)
  recur : ∀ a i w, weight i (a :: w) = ∑ j, (step a i j : ℝ) * weight j w
  finite : ∀ i, Summable (weight i)
  budget : ∀ i, ∑ a, ∑ j, |(step a i j : ℝ)| ≤ 1 / 4

namespace Weights

variable (W : Weights s ι)

def read (f : Bool) (i : ι) (w : Word s) : ℝ :=
  if f = true ∨ w = [] then W.weight i w else 0

@[simp] theorem read_true (i : ι) (w : Word s) :
    W.read true i w = W.weight i w := by simp [read]

@[simp] theorem read_empty (f : Bool) (i : ι) :
    W.read f i [] = W.endVec i := by simp [read,W.base]

theorem summable (f : Bool) (i : ι) : Summable (W.read f i) := by
  apply (W.finite i).norm.of_norm_bounded
  intro w
  unfold read
  split
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (W.weight i w)

variable [DecidableEq ι]

def move (f : Bool) (a : Tape s) : Matrix ι ι ℚ :=
  a.elim 1 fun k => if f then W.step k else 0

@[simp] theorem move_none (f : Bool) (i j : ι) :
    W.move f none i j = if i = j then 1 else 0 :=
  Matrix.one_apply

def shifted (f : Bool) (i : ι) (a : Tape s) (w : Word s) : ℝ :=
  ∑ j, (W.move f a i j : ℝ) * W.read a.isSome j w

theorem shifted_none (f : Bool) (i : ι) (w : Word s) :
    W.shifted f i none w = if w = [] then (W.endVec i : ℝ) else 0 := by
  simp [shifted,read,ite_mul,apply_ite Rat.cast]
  split <;> simp_all [W.base]

theorem shifted_some (f : Bool) (i : ι) (a : Letter s) (w : Word s) :
    W.shifted f i (some a) w = W.read f i (a :: w) := by
  cases f <;> simp [shifted,move,read,W.recur]

theorem shifted_nonzero (f : Bool) (i : ι) (a : Tape s) (w : Word s)
    (h : W.shifted f i a w ≠ 0) : a = none → w = [] := by
  rintro rfl
  exact of_not_not fun hn => h (by simp [shifted_none,hn])

theorem shifted_push (f : Bool) (i : ι) (a : Tape s) (w : Word s)
    (hw : a = none → w = []) :
    W.shifted f i a w = W.read f i (push a w) := by
  cases a with
  | some a => exact shifted_some W f i a w
  | none => simp [hw rfl,shifted_none,push]

def cost (f : Bool) (i : ι) (a : Tape s) : ℝ := ∑ j, |(W.move f a i j : ℝ)|

@[simp] theorem cost_none (f : Bool) (i : ι) : W.cost f i none = 1 := by
  simp [cost,apply_ite Rat.cast,apply_ite abs]

theorem cost_nonneg (f : Bool) (i : ι) (a : Tape s) : 0 ≤ W.cost f i a :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem cost_total (f : Bool) (i : ι) :
    ∑ a, W.cost f i a ≤ 5 / 4 := by
  rw [Fintype.sum_option,cost_none]
  cases f
  · norm_num [cost,move]
  · simp only [cost,move,Option.elim_some,ite_true]
    linarith [W.budget i]

end Weights

end HeineShephard.Sign
