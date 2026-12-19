module

public import HeineShephard.Arithmetic.General.Smoothing

/-!
# The explicit stochastic conjugation

The matrix Q is (1−α)I plus α times the constant matrix with entries
1/m. We exhibit its inverse and verify the simultaneous similarity and
the single affine map applied to both terminal column and cutpoint.
-/

@[expose] public section
noncomputable section
open Matrix

namespace HeineShephard.Arithmetic.General.Smoothing

variable {s m : ℕ} (e : Input s m)

def Q : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i j => (1-α e) * (1 : Matrix (Fin m) (Fin m) ℚ) i j + α e * unif j

def R : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i j => ((1 : Matrix (Fin m) (Fin m) ℚ) i j - α e * unif j) / (1-α e)

def rescale (x : ℚ) := affine e ((1-α e) * x + α e * midpoint e)

theorem strict_rescale : StrictMono (rescale e) := by
  intro x y h
  rw [rescale,rescale,affine_lt,add_lt_add_iff_right]
  exact mul_lt_mul_of_pos_left h (sub_pos.mpr (α_lt e))

theorem action {x : Fin m → ℚ} (hx : ∑ i, x i = 1) : x ᵥ* Q e = row e x := by
  funext j
  simp only [Matrix.vecMul,dotProduct,Q,Matrix.of_apply,mul_add,Finset.sum_add_distrib,
    ← Finset.sum_mul,hx,mul_left_comm _ (1-α e),← Finset.mul_sum,one_mul,Matrix.one_apply]
  simp [row]

variable [NeZero m]

theorem inverse_sum (i : Fin m) : ∑ j, R e i j = 1 := by
  simp only [R,Matrix.of_apply,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,
    unif_sum,Matrix.one_apply]
  simp [(sub_pos.mpr (α_lt e)).ne']

theorem RQ : R e * Q e = 1 := by
  ext i j
  change (R e i ᵥ* Q e) j = _
  rw [action e (inverse_sum e _),row,R,Matrix.of_apply,
    mul_div_cancel₀ _ (sub_pos.mpr (α_lt e)).ne',sub_add_cancel]

theorem Q_inverse : (Q e)⁻¹ = R e := Matrix.inv_eq_left_inv (RQ e)

theorem Q_step (h : Stochastic e) (a : Fin s) :
    Q e * step e a = transition e a * Q e := by
  ext i j
  let x := (1 : Matrix (Fin m) (Fin m) ℚ) i
  have hx : ∑ j, x j = 1 := by simp [x,Matrix.one_apply]
  have hP : x ᵥ* transition e a = transition e a i :=
    congrArg (fun M : Matrix (Fin m) (Fin m) ℚ => M i) (one_mul (transition e a))
  change (row e x ᵥ* step e a) j = (transition e a i ᵥ* Q e) j
  rw [intertwine e a hx,hP,action e (h.rows a i)]

theorem conjugation (h : Stochastic e) (a : Fin s) :
    step e a = (Q e)⁻¹ * transition e a * Q e := by
  rw [Q_inverse,Matrix.mul_assoc,← Q_step e h,← Matrix.mul_assoc,RQ,one_mul]

omit [NeZero m] in theorem initial_conjugation (h : Stochastic e) :
    row e (initial e) = initial e ᵥ* Q e := (action e h.prob).symm

theorem column_conjugation (i : Fin m) :
    column e i = rescale e (((Q e)⁻¹ *ᵥ terminal e) i) := by
  rw [Q_inverse,column,rescale]
  apply congrArg (affine e)
  simp only [Matrix.mulVec,dotProduct,R,Matrix.of_apply,div_mul_eq_mul_div,← Finset.sum_div,
    mul_div_cancel₀ _ (sub_pos.mpr (α_lt e)).ne',sub_mul,Finset.sum_sub_distrib,
    Matrix.one_apply,mul_assoc,← Finset.mul_sum,midpoint]
  simp

omit [NeZero m] in theorem level_conjugation : level e = rescale e (cut e) := rfl

end HeineShephard.Arithmetic.General.Smoothing
