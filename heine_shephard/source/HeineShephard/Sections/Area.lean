module

public import Mathlib.MeasureTheory.Group.Integral
public import HeineShephard.Sections.Reflection

/-! # Horizontal support faces and area by Fubini -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace HeineShephard.Sections

open HeineShephard.Arithmetic VolumePolynomials VolumePolynomials.BodySupport
open scoped Pointwise

/-- Total horizontal length of the two support faces. -/
def faceLength (K : K2) : ℝ :=
  volume.real (level K 0) + volume.real (level K (ht K))

theorem level_length {K : K2} {t : ℝ} (ht' : t ∈ Icc 0 (ht K)) :
    volume.real (level K t) = upper K t - lower K t := by
  rw [level_eq ht',Real.volume_real_Icc]
  exact max_eq_left (sub_nonneg.mpr (lower_le (upper_mem ht')))

theorem faceLength_eq (K : K2) :
    faceLength K = upper K 0 - lower K 0 + (upper K (ht K) - lower K (ht K)) := by
  rw [faceLength,level_length (left_mem_Icc.mpr (ht_nonneg K)),
    level_length (right_mem_Icc.mpr (ht_nonneg K))]

theorem faceLength_support (K : K2) :
    faceLength K = volume.real {x : ℝ | (x,-support K (-yAxis)) ∈ K} +
      volume.real {x : ℝ | (x,support K yAxis) ∈ K} := by
  rw [faceLength,level,level,bottom_top,add_zero]
  rfl

theorem level_empty {K : K2} {t : ℝ} (ht' : t ∉ Icc 0 (ht K)) : level K t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have hh := height_mem (K := K) (p := (x,bottom K+t)) hx
  exact ht' (by simpa using hh)

theorem section_integral (K : K2) :
    area K = ∫ t : ℝ, volume.real (level K t) := by
  have hm : MeasurableSet (K : Set P2) := K.isCompact.measurableSet
  have hi : Integrable ((K : Set P2).indicator (1 : P2 → ℝ)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod,integrable_indicator_iff hm]
    exact integrableOn_const K.isCompact.measure_lt_top.ne
  rw [area,← integral_indicator_one hm,Measure.volume_eq_prod,integral_prod_symm _ hi]
  rw [← integral_add_left_eq_self _ (bottom K)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [← integral_indicator_one (level_compact K t).measurableSet]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  by_cases hx : (x,bottom K+t) ∈ K
  · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ level K t from hx)]
    rfl
  · rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ level K t from hx)]

theorem area_integral (K : K2) :
    area K = ∫ t in (0:ℝ)..ht K, upper K t - lower K t := by
  rw [section_integral,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Icc 0 (ht K)) (fun _ ht' => by simp [level_empty ht']),
    intervalIntegral.integral_of_le (ht_nonneg K),← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun _ ht' => level_length ht'

/-- The first horizontal-section identity, also valid without height
normalization when the two slope laws have mass H. -/
theorem area_formula {K : K2} (hK : 0 < ht K) :
    area K = (E (leftLaw K) + E (rightLaw K)) / 4 + ht K * faceLength K / 2 := by
  have hl : IntervalIntegrable (lower K) volume 0 (ht K) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hK.le]
    exact lower_continuous hK
  have hr : IntervalIntegrable (upper K) volume 0 (ht K) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hK.le]
    exact upper_continuous hK
  rw [area_integral,intervalIntegral.integral_sub hr hl,right_distance hK,leftLaw,
    (lower_curve hK).distance_formula,faceLength_eq]
  ring

end HeineShephard.Sections
