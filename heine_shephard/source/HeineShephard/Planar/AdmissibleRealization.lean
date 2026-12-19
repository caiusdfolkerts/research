module

public import HeineShephard.Planar.Deficits

/-! Exact characterization (5.2) of the possible measures, including zero widths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace HeineShephard.Interaction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges PlanarInteraction
open HeineShephard.Planar

variable {w h : ℝ} {ρ : Slope}

theorem Admissible.balanced (ha : Admissible w h ρ) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    Balanced ha.directions := by
  constructor
  · rw [ha.integral hw hh (f := fun v => v.val.1) (by fun_prop)]
    norm_num [arm_x,dirX,dirY,deficitX,signOf,Fin.sum_univ_two]
    ring
  · rw [ha.integral hw hh (f := fun v => v.val.2) (by fun_prop)]
    norm_num [arm_y,dirX,dirY,deficitY,signOf,Fin.sum_univ_two]
    ring

theorem Admissible.variation (ha : Admissible w h ρ) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    (∫ v, |v.val.1| ∂(ha.directions : Measure Dir)) = 2 * w ∧
    (∫ v, |v.val.2| ∂(ha.directions : Measure Dir)) = 2 * h := by
  constructor
  · rw [ha.integral hw hh (f := fun v => |v.val.1|) (by fun_prop)]
    simp only [arm_abs_x,dirX,dirY,deficitX,signOf_abs,abs_zero,Fin.sum_univ_two]
    ring
  · rw [ha.integral hw hh (f := fun v => |v.val.2|) (by fun_prop)]
    simp only [arm_abs_y,dirX,dirY,deficitY,signOf_abs,abs_zero,Fin.sum_univ_two]
    ring

theorem Admissible.inverse (ha : Admissible w h ρ) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    cornerPush ha.directions = ρ := by
  let := ha.finite
  ext i j : 1
  suffices asFinite (cornerPush ha.directions i j) = asFinite (ρ i j) from
    congrArg (fun m : FiniteMeasure ℝ => (m : Measure ℝ)) this
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  simp only [asFinite,FiniteMeasure.toMeasure_mk,integral_cornerPush _ _ _ f.continuous.measurable]
  rw [ha.integral hw hh (f := fun v => weight i j v.val * f (atomSlope v.val))
    ((continuous_weighted i j f).comp continuous_subtype_val)]
  have hx (k : Fin 2) : weight i j (dirX k).val = 0 := by simp [dirX,weight,atomWeight]
  have hy (l : Fin 2) : weight i j (dirY l).val = 0 := by simp [dirY,weight,atomWeight]
  simp only [arm_corner,hx,hy,zero_mul,mul_zero,Finset.sum_const_zero,add_zero]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two]

theorem Admissible.realize (ha : Admissible w h ρ) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    ∃ K : Shape, width K = w ∧ height K = h ∧ corners K = ρ := by
  obtain ⟨K,hK⟩ := (minkowski_existence _).mpr (ha.balanced hw hh)
  obtain ⟨hx,hy⟩ := hK.variation
  rw [(ha.variation hw hh).1] at hx
  rw [(ha.variation hw hh).2] at hy
  exact ⟨K,by linarith,by linarith,hK.corners_eq.trans (ha.inverse hw hh)⟩

theorem admissible_iff (hw : 0 ≤ w) (hh : 0 ≤ h) :
    Admissible w h ρ ↔ ∃ K : Shape, width K = w ∧ height K = h ∧ corners K = ρ := by
  refine ⟨fun ha => ha.realize hw hh,?_⟩
  rintro ⟨K,rfl,rfl,rfl⟩
  exact corners_admissible K

theorem unit_iff : Admissible 1 1 ρ ↔ ∃ K : Shape, UnitWidths K ∧ corners K = ρ := by
  simp only [admissible_iff zero_le_one zero_le_one,UnitWidths,and_assoc]

end HeineShephard.Interaction
