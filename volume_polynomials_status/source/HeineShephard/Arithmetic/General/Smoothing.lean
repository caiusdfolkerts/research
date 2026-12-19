module

public import HeineShephard.Arithmetic.General.Positive

/-!
# A common positive affine normalization after conjugation

The new comparison is equivalent word by word to the original comparison.
This includes arbitrary rational input data for the terminal column and
the cutpoint. The output satisfies the probability range constraints.
-/

@[expose] public section
noncomputable section
open Matrix MatrixMortality

namespace HeineShephard.Arithmetic.General.Smoothing

variable {s m : ℕ} (e : Input s m)

def midpoint : ℚ := unif ⬝ᵥ terminal e

def threshold : ℚ := (1-α e) * cut e + α e * midpoint e

def width : ℚ := 1 + (|threshold e| + ∑ j, |terminal e j|)
def affine (x : ℚ) : ℚ := (width e + x) / (2 * width e)
def column (i : Fin m) : ℚ := affine e (terminal e i)
def level : ℚ := affine e (threshold e)

theorem width_pos : 0 < width e :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))

theorem affine_lt {x y : ℚ} : affine e x < affine e y ↔ x < y := by
  rw [affine,affine,div_lt_div_iff_of_pos_right (mul_pos (by norm_num) (width_pos e)),
    add_lt_add_iff_left]

theorem affine_prob {x : ℚ} (hx : |x| < width e) : 0 < affine e x ∧ affine e x < 1 := by
  have hw := mul_pos (by norm_num : (0:ℚ) < 2) (width_pos e)
  rw [affine,div_lt_iff₀ hw]
  obtain ⟨h1,h2⟩ := abs_lt.mp hx
  exact ⟨div_pos (by linarith) hw,by linarith⟩

theorem column_prob (i : Fin m) : 0 < column e i ∧ column e i < 1 := by
  apply affine_prob
  have h : |terminal e i| ≤ ∑ j, |terminal e j| :=
    Finset.single_le_sum (f := fun j => |terminal e j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  unfold width
  linarith [abs_nonneg (threshold e)]

theorem level_prob : 0 < level e ∧ level e < 1 := by
  apply affine_prob
  unfold width
  have hi : 0 ≤ ∑ j, |terminal e j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

theorem affine_dot {x : Fin m → ℚ} (hx : ∑ i, x i = 1) :
    x ⬝ᵥ column e = affine e (x ⬝ᵥ terminal e) := by
  simp only [column,affine,dotProduct,← mul_div_assoc,mul_add,
    ← Finset.sum_div,Finset.sum_add_distrib,← Finset.sum_mul,hx,one_mul]

theorem mix_dot (x : Fin m → ℚ) :
    row e x ⬝ᵥ terminal e = (1-α e) * (x ⬝ᵥ terminal e) + α e * midpoint e := by
  simp only [row,midpoint,dotProduct,add_mul,mul_assoc,
    Finset.sum_add_distrib,← Finset.mul_sum]

variable [NeZero m]

theorem value_formula (h : Stochastic e) (w : List (Fin s)) :
    (row e (initial e) ᵥ* wordProduct (step e) w) ⬝ᵥ column e =
      affine e ((1-α e) * value e w + α e * midpoint e) := by
  rw [word e h,affine_dot e (sum_row e (sum_prob e h w)),mix_dot]
  rfl

theorem acceptance (h : Stochastic e) (w : List (Fin s)) :
    level e < (row e (initial e) ᵥ* wordProduct (step e) w) ⬝ᵥ column e ↔ Accept e w := by
  rw [level,threshold,value_formula e h,affine_lt,add_lt_add_iff_right,
    mul_lt_mul_iff_right₀ (sub_pos.mpr (α_lt e))]
  rfl

theorem constant : (∀ i, level e - column e i = 0) ↔ ConstantCut e := by
  have ha : ∀ i, level e - column e i = 0 ↔ threshold e = terminal e i := by
    intro i
    rw [sub_eq_zero,level,column,affine,affine,
      div_left_inj₀ (mul_pos (by norm_num : (0:ℚ) < 2) (width_pos e)).ne',
      add_right_inj]
  have hu {c : ℚ} (h : ∀ i, c = terminal e i) : midpoint e = c := by
    simp only [midpoint,dotProduct,← h,← Finset.sum_mul,unif_sum,one_mul]
  simp only [ha,ConstantCut,deficit,sub_eq_zero]
  constructor
  · intro h i
    have hm := hu h
    have hp := mul_left_cancel₀ (sub_pos.mpr (α_lt e)).ne'
      (show (1-α e)*cut e = (1-α e)*threshold e by
        calc
          _ = threshold e - α e * midpoint e := by unfold threshold; ring
          _ = _ := by rw [hm]; ring)
    exact hp.trans (h i)
  · intro h i
    rw [threshold,hu h,← h i]
    ring

end HeineShephard.Arithmetic.General.Smoothing
