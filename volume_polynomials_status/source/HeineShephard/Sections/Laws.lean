module

public import VolumePolynomials.MinkowskiFunctional
public import HeineShephard.Sections.Chord
public import HeineShephard.Sections.Reflection

/-! # Supporting lines determine the two derivative laws -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace HeineShephard.Sections

open HeineShephard.Arithmetic VolumePolynomials VolumePolynomials.BodySupport
open scoped Pointwise

def direction (s : ℝ) : L2 := s • yAxis - xAxis

@[simp] theorem direction_apply (s : ℝ) (p : P2) : direction s p = s*p.2 - p.1 := rfl

def profile (K : K2) (s : ℝ) := support K (direction s) - s * bottom K

variable {K L : K2}

theorem profile_max (K : K2) (s : ℝ) :
    ∃ x ∈ Icc 0 (ht K), profile K s = s*x - lower K x ∧
      ∀ y ∈ Icc 0 (ht K), s*y - lower K y ≤ profile K s := by
  have hb (y : ℝ) (hy : y ∈ Icc 0 (ht K)) : s*y - lower K y ≤ profile K s := by
    have hp := le_support K (direction s) (lower_mem hy)
    rw [direction_apply] at hp
    dsimp only at hp
    rw [profile]
    linarith
  obtain ⟨p,hp,he⟩ := exists_support K (direction s)
  refine ⟨p.2 - bottom K,height_mem hp,le_antisymm ?_ (hb _ (height_mem hp)),hb⟩
  have hm : (p.1,bottom K + (p.2 - bottom K)) ∈ K := by simpa using hp
  rw [profile,← he,direction_apply]
  linarith [lower_le hm]

theorem left_tracks (hK : 0 < ht K) : Tracks (leftLaw K) (profile K) :=
  (lower_curve hK).tracks (profile_max K)

theorem right_tracks (hK : 0 < ht K) : Tracks (rightLaw K) (profile (turn K)) := by
  rw [right_eq_left_turn]
  exact left_tracks (by rw [turn_ht]; exact hK)

theorem bottom_add (K L : K2) : bottom (K+L) = bottom K + bottom L := by
  simp only [bottom,BodySupport.support_add]
  ring

theorem height_add (K L : K2) : ht (K+L) = ht K + ht L := breadth_add _ _ _

theorem profile_add (K L : K2) (s : ℝ) : profile (K+L) s = profile K s + profile L s := by
  simp only [profile,BodySupport.support_add,bottom_add]
  ring

theorem turn_add (K L : K2) : turn (K+L) = turn K + turn L := mapBody_add _ _ _

/-- The lower endpoint slope laws merge under Minkowski addition. -/
theorem left_add (hK : 0 < ht K) (hL : 0 < ht L) : leftLaw (K+L) = leftLaw K + leftLaw L := by
  have hp : 0 < ht (K+L) := by rw [height_add]; exact add_pos hK hL
  apply (left_tracks hp).unique
  exact ((left_tracks hK).add (left_tracks hL)).congr (by intro s t; rw [profile_add,profile_add])

/-- Likewise for the upper endpoint. -/
theorem right_add (hK : 0 < ht K) (hL : 0 < ht L) :
    rightLaw (K+L) = rightLaw K + rightLaw L := by
  rw [right_eq_left_turn,right_eq_left_turn,right_eq_left_turn,turn_add]
  exact left_add (by rwa [turn_ht]) (by rwa [turn_ht])

end HeineShephard.Sections
