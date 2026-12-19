module

public import HeineShephard.Arithmetic.CrossTriples
public import VolumePolynomials.BodyFrames

/-! Projection along a reference segment. We put its lower endpoint at
the origin, as translations of the individual bodies do not affect the
mixed volumes. -/

@[expose] public section
noncomputable section

open VolumePolynomials VolumePolynomials.Holonomy MeasureTheory
open scoped Pointwise

namespace HeineShephard.Arithmetic

def spoke (v : P3) : K3 := segmentBody 0 v

theorem spoke_origin (a b : P3) : segmentBody a b = translateBody a (spoke (b-a)) := by
  simp [spoke]

theorem spoke_neg (v : P3) : spoke (-v) = translateBody (-v) (spoke v) := by
  rw [spoke, spoke, translate_segmentBody, add_zero, neg_add_cancel]
  exact body_eq_segmentBody (segment_symm _ _ _)

theorem spoke_image (T : P3 →L[ℝ] P3) (v : P3) : mapBody T (spoke v) = spoke (T v) := by
  rw [spoke, map_segmentBody, map_zero, spoke]

theorem bar_as_segment (v : P2) :
    bar v = translateBody ((-(1/2):ℝ) • v) (segmentBody 0 v) := by
  apply ConvexBody.ext
  change PlanarExtrusion.centeredSegment v = _
  rw [PlanarExtrusion.centeredSegment_eq_translate, translateBody, ConvexBody.coe_add,
    coe_pointBody, coe_segmentBody, segment_eq_image]
  simp only [smul_zero, zero_add]
  rfl

theorem polar_segment (K : K2) (v : P2) :
    polar K (segmentBody 0 v) = breadth K (detDir v) := by
  rw [← polar_bar, bar_as_segment, polar_translate_right]

theorem polar_segments (v w : P2) :
    polar (segmentBody 0 v) (segmentBody 0 w) = |v.1 * w.2 - v.2 * w.1| := by
  rw [← polar_bars, bar_as_segment, bar_as_segment, polar_translate_left, polar_translate_right]

def quotient (T : P3 ≃L[ℝ] (ℝ × P2)) : P3 →L[ℝ] P2 :=
  (ContinuousLinearMap.snd ℝ ℝ P2).comp T.toContinuousLinearMap

theorem spoke_extrusion (T : P3 ≃L[ℝ] (ℝ × P2)) (hT : MeasurePreserving T volume volume)
    {v : P3} {c : ℝ} (hv : T v = (c,0)) (hc : 0 ≤ c) (K : K3) :
    volume.real ((K + spoke v : K3) : Set P3) =
      volume.real (K : Set P3) + c * area (mapBody (quotient T) K) := by
  have h := ProductExtrusion.realVolume_add_origin_segment_nonneg T hT K.isCompact K.convex
    hv hc (zero_le_one : (0 : ℝ) ≤ 1)
  rw [one_mul, PlanarExtrusion.projection, Set.image_image] at h
  rw [spoke, ConvexBody.coe_add, coe_segmentBody, segment_eq_image]
  simp only [smul_zero, zero_add]
  exact h

theorem triple_spoke (T : P3 ≃L[ℝ] (ℝ × P2)) (hT : MeasurePreserving T volume volume)
    {v : P3} {c : ℝ} (hv : T v = (c,0)) (hc : 0 ≤ c) (K L : K3) :
    triple K L (spoke v) = c * polar (mapBody (quotient T) K) (mapBody (quotient T) L) := by
  have h := spoke_extrusion T hT hv hc (0 : K3)
  have hz : volume.real ((0:K3) : Set P3) = 0 := by
    simpa using volume_Bplane (0 : K2)
  rw [zero_add, hz, map_zero_body, area_zero, mul_zero, zero_add] at h
  rw [triple_difference dim3, spoke_extrusion T hT hv hc, spoke_extrusion T hT hv hc,
    spoke_extrusion T hT hv hc, h, mapBody_add, area_plus]
  ring

end HeineShephard.Arithmetic
