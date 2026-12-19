module

public import HeineShephard.Planar.Products
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.IntermediateValue

/-! # A real null eigenray of four Lorentz reflections

The coordinate update matrix interpolates between an upper triangular
matrix with positive determinant and twice the given matrix, with negative
determinant. A zero in the open interval produces a positive multiplier
strictly below one. No classification of Lorentz isometries is needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
namespace HeineShephard.Planar

variable {B : Mat 4}

theorem AtMostOnePositive.det4 (h : AtMostOnePositive B) (hn : Nonnegative B) :
    B.det ≤ 0 := by
  have hb := h.choose
  have ht := eigen_sum_nonneg hb hn
  rw [← eigen_prod hb, Fin.prod_univ_four]
  rw [Fin.sum_univ_four] at ht
  rcases le_or_gt (hb.eigenvalues 0) 0 with h0 | h0
  · rcases le_or_gt (hb.eigenvalues 1) 0 with h1 | h1
    · rcases le_or_gt (hb.eigenvalues 2) 0 with h2 | h2
      · exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos h0 h1) h2)
          (by linarith)
      · exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h0 h1) h2.le)
          (h.others hb h2 (by decide))
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg h0 h1.le) (h.others hb h1 (by decide)))
        (h.others hb h1 (by decide))
  · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos h0.le (h.others hb h0 (by decide)))
      (h.others hb h0 (by decide))) (h.others hb h0 (by decide))

namespace Reflections

/-- After updates 0 through i−1 the earlier coordinates have been
multiplied by t. This matrix gives the equations for the next updates. -/
def system (B : Mat 4) (t : ℝ) : Mat 4 :=
  Matrix.of fun i j => if j < i then 2*t*B i j else
    if j = i then (1+t)*B i j else 2*B i j

theorem system_apply (B : Mat 4) (t : ℝ) (i j : Fin 4) :
    system B t i j = if j < i then 2*t*B i j else
      if j = i then (1+t)*B i j else 2*B i j := rfl

theorem system_continuous (B : Mat 4) : Continuous (system B) := by
  apply continuous_matrix
  intro i j
  simp only [system_apply]
  split_ifs <;> fun_prop

theorem system_zero (B : Mat 4) : (system B 0).det = ∏ i, B i i := by
  have ht : (system B 0).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [system_apply, h]
  simp [det_of_isUpperTriangular ht, system_apply]

theorem system_one (B : Mat 4) : system B 1 = (2:ℝ) • B := by
  ext i j
  rw [system_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem parameter (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hne : B.det ≠ 0) (hp : ∀ i, 0 < B i i) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ x : Vec 4, x ≠ 0 ∧ system B t *ᵥ x = 0 := by
  have h0 : 0 < (system B 0).det := by
    rw [system_zero]
    exact prod_pos fun i _ => hp i
  have h1 : (system B 1).det < 0 := by
    rw [system_one, det_smul]
    exact mul_neg_of_pos_of_neg (by positivity)
      ((((indexOne_iff hb).mp hi).det4 hn).lt_of_ne hne)
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo' (zero_le_one' ℝ)
    (system_continuous B).matrix_det.continuousOn ⟨h1,h0⟩
  exact ⟨t,ht.1,ht.2,Matrix.exists_mulVec_eq_zero_iff.mpr he⟩

end Reflections
end HeineShephard.Planar
