module

public import HeineShephard.Curvature.Plane
public import PaperLib.MeasureTheory.Group.OrthogonalHaar

/-!
# Rotation averages

The group is the full orthogonal group, including reflections, with Haar
probability measure. We use the weights and normalization of Lemma 4.1.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MeasureTheory Metric Matrix.OrthogonalGroup
open scoped RealInnerProductSpace Matrix

variable {d : ℕ}

abbrev Rotation (d : ℕ) := Matrix.orthogonalGroup (Fin d) ℝ
abbrev haar (d : ℕ) := haarProbMeasure d

def peak (U : Rotation d) : ℝ := 1 + U.val.trace / (d : ℝ)

def mass (d k : ℕ) : ℝ := ∫ U : Rotation d, peak U ^ k ∂haar d

def average (k : ℕ) (h : Sphere d → ℝ) (u : Sphere d) : ℝ :=
  (mass d k)⁻¹ * ∫ U : Rotation d, peak U ^ k * h (actSphere U u) ∂haar d

def errorSq (d k : ℕ) : ℝ := 2 * (d : ℝ) * (2 - mass d (k + 1) / mass d k)

@[fun_prop]
theorem continuous_peak (d : ℕ) : Continuous (peak (d := d)) := by
  unfold peak
  exact continuous_const.add ((continuous_coe_matrix d).matrix_trace.div_const _)

theorem column_action (U : Rotation d) (a i : Fin d) :
    (actSphere U (axis a)).val i = U.val i a := by
  rw [coe_actSphere, axis, toLinearIsometryEquiv_single]
  rfl

theorem exists_act (u v : Sphere d) :
    ∃ U : Rotation d, actSphere U u = v := by
  obtain ⟨A, hA⟩ := exists_rotation u v
  obtain ⟨U, rfl⟩ := toLinearIsometryEquiv_surjective d A
  exact ⟨U, Subtype.ext ((coe_actSphere U u).trans hA)⟩

theorem peak_comm (U V : Rotation d) : peak (U * V) = peak (V * U) := by
  have he : (U * V).val.trace = (V * U).val.trace := Matrix.trace_mul_comm U.val V.val
  rw [peak, peak, he]

theorem peak_one (hd : 0 < d) : peak (1 : Rotation d) = 2 := by
  change 1 + (1 : Matrix (Fin d) (Fin d) ℝ).trace / (d : ℝ) = 2
  rw [Matrix.trace_one, Fintype.card_fin, div_self (by positivity)]
  norm_num

theorem peak_bounds (hd : 0 < d) (U : Rotation d) : 0 ≤ peak U ∧ peak U ≤ 2 := by
  have hdiag (i : Fin d) : |U.val i i| ≤ 1 := by
    rw [← column_action]
    exact abs_coordinate_le _ _
  have h : |U.val.trace| ≤ (d : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdiag i)).trans (by simp)
  have hd' : (0 : ℝ) < d := by positivity
  have h₁ : |U.val.trace / (d : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hd', div_le_one hd']
    exact h
  unfold peak
  constructor <;> linarith [(abs_le.mp h₁).1, (abs_le.mp h₁).2]

theorem sum_displacement (hd : 0 < d) (U : Rotation d) :
    ∑ i : Fin d, ‖(actSphere U (axis i)).val - (axis i).val‖ ^ 2 =
      2 * (d : ℝ) * (2 - peak U) := by
  have he (i : Fin d) : ‖(actSphere U (axis i)).val - (axis i).val‖ ^ 2 =
      2 - 2 * U.val i i := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, real_inner_comm,
      inner_axis, column_action]
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, ← Finset.mul_sum, peak, Matrix.trace]
  simp only [Matrix.diag_apply]
  field_simp
  ring

theorem displacement (hd : 0 < d) (U : Rotation d) (u : Sphere d) :
    ‖(actSphere U u).val - u.val‖ ^ 2 ≤ 2 * (d : ℝ) * (2 - peak U) := by
  let a : Fin d := ⟨0, hd⟩
  obtain ⟨A, he⟩ := exists_act (axis a) u
  let V := A⁻¹ * U * A
  have hV : peak V = peak U := by
    rw [show V = A⁻¹ * U * A from rfl, peak_comm, ← mul_assoc, mul_inv_cancel, one_mul]
  have heq : ‖(actSphere V (axis a)).val - (axis a).val‖ =
      ‖(actSphere U u).val - u.val‖ := by
    rw [← (toLinearIsometryEquiv A).norm_map, map_sub, ← coe_actSphere, ← coe_actSphere,
      ← actSphere_mul, show A * V = U * A by unfold V; group, actSphere_mul, he]
  rw [← hV, ← sum_displacement hd, ← heq]
  exact Finset.single_le_sum (fun i _ => sq_nonneg ‖(actSphere V (axis i)).val - (axis i).val‖)
    (Finset.mem_univ a)

theorem mass_pos (hd : 0 < d) (k : ℕ) : 0 < mass d k := by
  have hc : Continuous (fun U : Rotation d => peak U ^ k) := by fun_prop
  exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (.of_compactSpace _)
    (fun U => pow_nonneg (peak_bounds hd U).1 _) (by rw [peak_one hd]; positivity)

end HeineShephard.Curvature
