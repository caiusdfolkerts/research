module

public import HeineShephard.Curvature.Rotations

/-!
# The stabilizer of the first axis

The block embedding of O(d) in O(d+1) identifies its image exactly
with the stabilizer. Equal inner product with the first axis is the
criterion for two unit vectors to lie in the same stabilizer orbit.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open Matrix.OrthogonalGroup Metric
open scoped Matrix RealInnerProductSpace

variable {d : ℕ}

def tail (d : ℕ) : Rotation d →* Rotation (d + 1) := fromBlocksTail (d + 1)

@[simp]
theorem tail_zero_zero (U : Rotation d) : (tail d U).val 0 0 = 1 :=
  fromBlocksTail_apply_zero_zero (d + 1) U

@[simp]
theorem tail_zero_succ (U : Rotation d) (i : Fin d) : (tail d U).val 0 i.succ = 0 :=
  fromBlocksTail_apply_zero_succ (d + 1) U i

@[simp]
theorem tail_succ_zero (U : Rotation d) (i : Fin d) : (tail d U).val i.succ 0 = 0 :=
  fromBlocksTail_apply_succ_zero (d + 1) U i

@[simp]
theorem tail_succ_succ (U : Rotation d) (i j : Fin d) :
    (tail d U).val i.succ j.succ = U.val i j :=
  fromBlocksTail_apply_succ_succ (d + 1) U i j

@[fun_prop]
theorem continuous_tail (d : ℕ) : Continuous (tail d) := continuous_fromBlocksTail (d + 1)

@[simp]
theorem tail_fixes (U : Rotation d) : actSphere (tail d U) (axis 0) = axis 0 := by
  apply Subtype.ext
  ext i
  rw [column_action]
  cases i using Fin.cases <;> simp [axis]

theorem exists_tail {U : Rotation (d + 1)} (hu : actSphere U (axis 0) = axis 0) :
    ∃ B : Rotation d, tail d B = U := by
  have h₀ : U.val 0 0 = 1 := by rw [← column_action, hu]; simp [axis]
  have hc (i : Fin d) : U.val i.succ 0 = 0 := by rw [← column_action, hu]; simp [axis]
  have hr (j : Fin d) : U.val 0 j.succ = 0 := by
    rw [← column_action, ← inner_axis, ← hu, inner_actSphere, inner_axis]
    simp [axis]
  let V : Matrix (Fin d) (Fin d) ℝ := U.val.submatrix Fin.succ Fin.succ
  have hV : V ∈ Rotation d := by
    rw [Matrix.mem_orthogonalGroup_iff']
    have he := (Matrix.mem_orthogonalGroup_iff' _ _).mp U.property
    ext i j
    have hij := congrArg (fun A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ => A i.succ j.succ) he
    simpa [V, Matrix.mul_apply, Fin.sum_univ_succ, hr, Matrix.one_apply] using hij
  let B : Rotation d := ⟨V, hV⟩
  refine ⟨B, Subtype.ext ?_⟩
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · rw [tail_zero_zero, h₀]
  · rw [tail_zero_succ, hr]
  · rw [tail_succ_zero, hc]
  · rw [tail_succ_succ]
    rfl

theorem exists_stabilizer {u v : Sphere (d + 1)} (h : u.val 0 = v.val 0) :
    ∃ B : Rotation d, actSphere (tail d B) u = v := by
  obtain ⟨A, h₁, h₂⟩ := exists_rotation_fixing (x := (axis 0).val) u v
    (by rw [inner_axis, inner_axis, h])
  obtain ⟨U, rfl⟩ := toLinearIsometryEquiv_surjective (d + 1) A
  obtain ⟨B, hB⟩ := exists_tail (U := U) (Subtype.ext ((coe_actSphere U _).trans h₁))
  exact ⟨B, by rw [hB]; exact Subtype.ext ((coe_actSphere U _).trans h₂)⟩

theorem double_coset {U V : Rotation (d + 1)} (h : U.val 0 0 = V.val 0 0) :
    ∃ A B : Rotation d, U = tail d A * V * tail d B := by
  obtain ⟨A, he⟩ := exists_stabilizer
    (u := actSphere V (axis 0)) (v := actSphere U (axis 0))
    (by rw [column_action, column_action, h])
  have hh : actSphere ((tail d A * V)⁻¹ * U) (axis 0) = axis 0 := by
    rw [actSphere_mul, ← he, ← actSphere_mul (tail d A) V, actSphere_inv_actSphere]
  obtain ⟨B, hB⟩ := exists_tail hh
  exact ⟨A, B, by rw [hB, mul_inv_cancel_left]⟩

end HeineShephard.Curvature
