module

public import HeineShephard.Sections.Faces
public import HeineShephard.Sections.Energy
public import HeineShephard.Arithmetic.Shear

/-! # The unit shear and polarization -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace HeineShephard.Sections

open HeineShephard.Arithmetic VolumePolynomials VolumePolynomials.BodySupport
open scoped Pointwise

open HeineShephard.Arithmetic.Shear

theorem area_shear (K : K2) : area (shear K) = area K := by
  rw [shear,R,area_map,tilt_det,abs_one,one_mul]

theorem height_shear (K : K2) : ht (shear K) = ht K := by
  have he : yAxis.comp R = yAxis := by
    apply ContinuousLinearMap.ext
    intro p
    simp
  rw [ht,shear,breadth_map,he]
  rfl

theorem bottom_shear (K : K2) : bottom (shear K) = bottom K := by
  have he : (-yAxis).comp R = -yAxis := by
    apply ContinuousLinearMap.ext
    intro p
    simp
  rw [bottom,shear,MixedVolume.SeriesSupport.support_map,he]
  rfl

theorem turn_shear (K : K2) : turn (shear K) = shear (turn K) := by
  unfold turn shear
  rw [mapBody_comp,mapBody_comp]
  congr 1
  apply ContinuousLinearMap.ext
  intro p
  simp

theorem level_shear (K : K2) (t : ℝ) :
    level (shear K) t = (fun x => x+(bottom K+t)) '' level K t := by
  ext x
  change (x,bottom (shear K)+t) ∈ (shear K : Set P2) ↔ _
  rw [bottom_shear,shear,coe_mapBody]
  constructor
  · rintro ⟨⟨a,b⟩,hp,he⟩
    rw [R_apply] at he
    have ha : a+b=x := congrArg Prod.fst he
    have hb : b=bottom K+t := congrArg Prod.snd he
    subst b
    exact ⟨a,hp,ha⟩
  · rintro ⟨a,hp,rfl⟩
    exact ⟨(a,bottom K+t),hp,by rw [R_apply]⟩

theorem level_length_shear {K : K2} {t : ℝ} (ht' : t ∈ Icc 0 (ht K)) :
    volume.real (level (shear K) t) = volume.real (level K t) := by
  rw [level_shear,level_eq ht',image_add_const_Icc,
    Real.volume_real_Icc,Real.volume_real_Icc,add_sub_add_right_eq_sub]

theorem faceLength_shear (K : K2) : faceLength (shear K) = faceLength K := by
  rw [faceLength,faceLength,height_shear,level_length_shear (left_mem_Icc.mpr (ht_nonneg K)),
    level_length_shear (right_mem_Icc.mpr (ht_nonneg K))]

theorem profile_shear (K : K2) (s : ℝ) :
    profile (shear K) s = profile K (s-1) - bottom K := by
  have he : (direction s).comp R = direction (s-1) := by
    apply ContinuousLinearMap.ext
    intro p
    simp
    ring
  rw [profile,profile,bottom_shear,shear,MixedVolume.SeriesSupport.support_map,he]
  ring

variable {K : K2}

theorem left_shear (hK : 0 < ht K) : leftLaw (shear K) = shift (leftLaw K) 1 := by
  have hp : 0 < ht (shear K) := by rwa [height_shear]
  apply (left_tracks hp).unique
  apply ((left_tracks hK).shifted 1).congr
  intro s t
  rw [profile_shear,profile_shear]
  ring

theorem right_shear (hK : 0 < ht K) : rightLaw (shear K) = shift (rightLaw K) 1 := by
  rw [right_eq_left_turn,turn_shear,right_eq_left_turn]
  exact left_shear (by rwa [turn_ht])

/-- Polarizing the section area formula with the unit shear. -/
theorem mixed_formula (hK : 0 < ht K) :
    mixed K - area K = (T (leftLaw K) + T (rightLaw K)) / 4 := by
  have hp : 0 < ht (shear K) := by rwa [height_shear]
  have ha := area_formula (K := K+shear K) (by rw [height_add]; exact add_pos hK hp)
  rw [area_plus,polar_eq,area_shear,left_add hK hp,right_add hK hp,left_shear hK,right_shear hK,
    E_shift (left_moment hK),E_shift (right_moment hK),height_add,height_shear,
    faceLength_add,faceLength_shear] at ha
  linarith [area_formula hK]

end HeineShephard.Sections
