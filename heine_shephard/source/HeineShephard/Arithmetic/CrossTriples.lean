module

public import HeineShephard.Arithmetic.PlanarMaps
public import HeineShephard.Arithmetic.Triple
public import VolumePolynomials.CrossPlaneVolume
public import VolumePolynomials.ProjectionCoordinates

/-! The two coordinate planes in three dimensions. -/

@[expose] public section
noncomputable section

open Module VolumePolynomials VolumePolynomials.Holonomy MeasureTheory
open scoped Pointwise

namespace HeineShephard.Arithmetic

abbrev P3 := Space 3
abbrev K3 := Body 3

theorem dim3 : finrank ℝ P3 = 3 := by simp [P3,Space]

def Bplane (K : K2) : K3 := mapBody embedXZ K
def Cplane (K : K2) : K3 := mapBody embedXY K

theorem Bplane_add (K L : K2) : Bplane K + Bplane L = Bplane (K+L) :=
  (mapBody_add _ _ _).symm

theorem Cplane_add (K L : K2) : Cplane K + Cplane L = Cplane (K+L) :=
  (mapBody_add _ _ _).symm

theorem map_zero_body {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) : mapBody f 0 = 0 :=
  map_zero (mapBodyHom f)

theorem map_id_body {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ConvexBody E) : mapBody (ContinuousLinearMap.id ℝ E) K = K := by
  apply ConvexBody.ext
  rw [coe_mapBody]
  exact Set.image_id _

@[simp] theorem Bplane_zero : Bplane 0 = 0 := map_zero_body _
@[simp] theorem Cplane_zero : Cplane 0 = 0 := map_zero_body _

theorem ht_add (K L : K2) : ht (K+L) = ht K + ht L := breadth_add K L _

@[simp] theorem ht_zero : ht 0 = 0 := by
  have h := ht_add 0 0
  rw [add_zero] at h
  linarith

@[simp] theorem area_zero : area 0 = 0 := by
  have h := polar_self 0
  rw [polar_zero_left] at h
  linarith

theorem plane_sum (K L : K2) :
    volume.real ((Bplane K + Cplane L : K3) : Set P3) =
      area K * ht L + ht K * area L := by
  let T := (coordinateExtract 0).toContinuousLinearEquiv
  have hT : MeasurePreserving T volume volume := coordinateExtract_measurePreserving _
  have hB : T.toContinuousLinearMap.comp embedXZ = CrossPlaneVolume.secondPlane := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have hC : T.toContinuousLinearMap.comp embedXY = CrossPlaneVolume.firstPlane := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have he : T '' ((Bplane K + Cplane L : K3) : Set P3) =
      CrossPlaneVolume.planeSum (L : Set P2) (K : Set P2) := by
    change ((mapBody T.toContinuousLinearMap (Bplane K + Cplane L)) : Set (ℝ × P2)) = _
    rw [Bplane, Cplane, mapBody_add, mapBody_comp, mapBody_comp, hB, hC, add_comm]
    rfl
  rw [← ProductExtrusion.realVolume_image_of_measurePreserving T hT, he,
    CrossPlaneVolume.realVolume_planeSum L.isCompact K.isCompact L.convex K.convex]
  change area L * volume.real (Prod.snd '' (K : Set P2)) +
    volume.real (Prod.snd '' (L : Set P2)) * area K = _
  rw [ht_volume, ht_volume]
  ring

theorem volume_Bplane (K : K2) : volume.real (Bplane K : Set P3) = 0 := by
  simpa using plane_sum K 0

theorem volume_Cplane (K : K2) : volume.real (Cplane K : Set P3) = 0 := by
  simpa using plane_sum 0 K

theorem triple_BBB (K L U : K2) : triple (Bplane K) (Bplane L) (Bplane U) = 0 := by
  simp only [triple_difference dim3, Bplane_add, volume_Bplane]
  ring

theorem triple_CCC (K L U : K2) : triple (Cplane K) (Cplane L) (Cplane U) = 0 := by
  simp only [triple_difference dim3, Cplane_add, volume_Cplane]
  ring

theorem triple_BBC (K L U : K2) :
    triple (Bplane K) (Bplane L) (Cplane U) = polar K L * ht U := by
  simp only [triple_difference dim3, Bplane_add, volume_Bplane, volume_Cplane, plane_sum,
    ht_add, area_plus]
  ring

theorem triple_CCB (K L U : K2) :
    triple (Cplane K) (Cplane L) (Bplane U) = polar K L * ht U := by
  have h (X : K2) : volume.real ((Cplane X + Bplane U : K3) : Set P3) =
      area U * ht X + ht U * area X := by rw [add_comm, plane_sum]
  simp only [triple_difference dim3, Cplane_add, volume_Bplane, volume_Cplane, h,
    ht_add, area_plus]
  ring

end HeineShephard.Arithmetic
