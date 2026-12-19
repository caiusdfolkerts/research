module

public import HeineShephard.Curvature.Stabilizer

/-!
# A representative of each double coset

In the two-plane spanned by the distinguished axes we use the orthogonal
matrix with rows (z,w) and (−w,z). After multiplying by a stabilizer
element its trace is affine in z and independent of w.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open Matrix.OrthogonalGroup Metric
open scoped Matrix RealInnerProductSpace

variable {d : ℕ} {a b : Fin d} {z w : ℝ}

def planeRow (a b : Fin d) (z w : ℝ) (i : Fin d) : Euclid d :=
  if i = a then plane a b z w else if i = b then plane a b (-w) z
  else EuclideanSpace.single i 1

theorem plane_pair (hab : a ≠ b) (z w p q : ℝ) :
    ⟪plane a b z w, plane a b p q⟫ = z * p + w * q := by
  conv_lhs => lhs; rw [plane]
  rw [inner_add_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
    plane_left hab, plane_right hab]
  simp

theorem planeRow_pair (hab : a ≠ b) (hw : z ^ 2 + w ^ 2 = 1) (i j : Fin d) :
    ⟪planeRow a b z w i, planeRow a b z w j⟫ = if i = j then 1 else 0 := by
  unfold planeRow
  split_ifs with h₁ h₂ h₃ h₄ <;> try subst_vars
  all_goals try contradiction
  all_goals simp_all only [plane_pair hab, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
  all_goals first
    | rw [plane_else (by grind) (by grind)]
    | nlinarith
    | simp_all

def planeRotation (hab : a ≠ b) (hw : z ^ 2 + w ^ 2 = 1) : Rotation d :=
  ⟨Matrix.of fun i j => planeRow a b z w i j, by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    have he := planeRow_pair hab hw j i
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at he
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      dotProduct, eq_comm] using he⟩

theorem planeRotation_entry (hab : a ≠ b) (hw : z ^ 2 + w ^ 2 = 1) :
    (planeRotation hab hw).val a a = z := by
  change planeRow a b z w a a = z
  rw [planeRow, ite_eq_left rfl, plane_left hab]

def intercept (j : Fin d) (B : Rotation d) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, B.val i i

def slope (j : Fin d) (B : Rotation d) : ℝ := 1 + B.val j j

@[fun_prop]
theorem continuous_intercept (j : Fin d) : Continuous (intercept j) := by
  unfold intercept
  exact continuous_finsetSum _ (fun i _ => continuous_coe_matrix_apply i i)

@[fun_prop]
theorem continuous_slope (j : Fin d) : Continuous (slope j) :=
  continuous_const.add (continuous_coe_matrix_apply j j)

theorem trace_plane_tail (j : Fin d) (hw : z ^ 2 + w ^ 2 = 1) (B : Rotation d) :
    (planeRotation (Fin.succ_ne_zero j).symm hw * tail d B).val.trace =
      intercept j B + slope j B * z := by
  let U := planeRotation (Fin.succ_ne_zero j).symm hw
  let V := tail d B
  let M := U.val * V.val
  have he (i : Fin (d + 1)) :
      M i i = ∑ r, planeRow 0 j.succ z w i r * (tail d B).val r i := rfl
  have h₀ : M 0 0 = z := by
    rw [he, Fin.sum_univ_succ]
    simp [planeRow, plane_left (Fin.succ_ne_zero j).symm]
  have hj : M j.succ j.succ = z * B.val j j := by
    rw [he, Fin.sum_univ_succ]
    simp only [tail_zero_succ, mul_zero, zero_add, tail_succ_succ]
    rw [Finset.sum_eq_single j]
    · rw [planeRow, ite_eq_right (Fin.succ_ne_zero j), ite_eq_left rfl,
        plane_right (Fin.succ_ne_zero j).symm]
    · intro i _ hi
      rw [planeRow, ite_eq_right (Fin.succ_ne_zero j), ite_eq_left rfl,
        plane_else (Fin.succ_ne_zero i) (by simp [hi]), zero_mul]
    · simp
  have hi (i : Fin d) (h : i ≠ j) : M i.succ i.succ = B.val i i := by
    rw [he, Fin.sum_univ_succ]
    simp [planeRow, h]
  change M.trace = _
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), h₀, hj]
  have hh : ∑ i ∈ Finset.univ.erase j, M i.succ i.succ = intercept j B :=
    Finset.sum_congr rfl fun i h => hi i (Finset.mem_erase.mp h).1
  rw [hh, slope]
  ring

end HeineShephard.Curvature
