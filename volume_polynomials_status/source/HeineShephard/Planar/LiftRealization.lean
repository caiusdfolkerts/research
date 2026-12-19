module

public import HeineShephard.Planar.LiftNormalization
public import HeineShephard.Planar.LiftCone
public import VolumePolynomials.PlanarCubicVolume

/-! # From the normalized data to cubic and lifted realizations

Adapted from Caius Folkerts' VolumePolynomials.PlanarCubicVolume.
The four parameters in §5.1 are independent, in particular the two
coefficients b and c can differ.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Module VolumePolynomials
open scoped Pointwise BigOperators
namespace HeineShephard.Interaction

open PlanarExtrusion
open PlanarInteraction (coordinateVolume coordinate_volume_formula cubicTuple volumeFunction_cubicTuple)

theorem normalized_coordinate_volume {R u b c : ℝ} (D : NormalizedPlanarData R u b c)
    (harea : volume.real (D.A : Set Plane) = u * D.T)
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) :
    coordinateVolume D.A D.B D.C t = D.T * Cubic.value R u b c t := by
  rw [coordinate_volume_formula _ _ _ t ht, harea, D.B_area, D.C_area,
    D.A_width, D.A_height, D.B_width, D.B_height, D.C_width, D.C_height, D.triple_value]
  dsimp only [Cubic.value]
  ring

theorem normalized_cubic_realizes {R u b c : ℝ} (D : NormalizedPlanarData R u b c)
    (harea : volume.real (D.A : Set Plane) = u * D.T) :
    Realizes (cubicTuple D.A D.B D.C) ((D.T) • Cubic.coefficients R u b c) := by
  intro t ht
  rw [evaluate_smul, Cubic.evaluate_coefficients, volumeFunction_cubicTuple,
    normalized_coordinate_volume D harea t ht]

def cubicDilation {R u b c : ℝ} (D : NormalizedPlanarData R u b c) : ℝ :=
  (1 / D.T) ^ ((3 : ℝ)⁻¹)

theorem normalized_mem_volumeLocus {R u b c : ℝ} (D : NormalizedPlanarData R u b c)
    (harea : volume.real (D.A : Set Plane) = u * D.T) :
    Cubic.coefficients R u b c ∈ VolumeLocus 3 3 := by
  have hbase : 0 ≤ 1 / D.T := (div_pos (by norm_num) D.T_pos).le
  have hr : 0 ≤ cubicDilation D := Real.rpow_nonneg hbase _
  have hp : cubicDilation D ^ 3 = 1 / D.T :=
    Real.rpow_inv_natCast_pow hbase (by decide)
  have h := (normalized_cubic_realizes D harea).dilate hr
  rw [hp, smul_smul, show 1 / D.T * (D.T) = 1 by field_simp [D.T_pos.ne'], one_smul] at h
  exact ⟨fun i => cubicDilation D • cubicTuple D.A D.B D.C i, h⟩

end HeineShephard.Interaction
