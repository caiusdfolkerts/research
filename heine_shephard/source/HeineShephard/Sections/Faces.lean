module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import HeineShephard.Sections.Area
public import HeineShephard.Sections.Laws

/-! # Horizontal faces of Minkowski sums -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace HeineShephard.Sections

open HeineShephard.Arithmetic VolumePolynomials VolumePolynomials.BodySupport
open scoped Pointwise

variable {K L : K2} {t u : ℝ}

theorem extreme_add (h : (t = 0 ∧ u = 0) ∨ (t = ht K ∧ u = ht L)) :
    level (K+L) (t+u) = level K t + level L u := by
  ext x
  change (x,bottom (K+L) + (t+u)) ∈ ((K+L : K2) : Set P2) ↔ _
  rw [bottom_add,ConvexBody.coe_add,Set.mem_add,Set.mem_add]
  constructor
  · rintro ⟨⟨a,b⟩,ha,⟨c,d⟩,hc,he⟩
    have he₁ : a+c=x := congrArg Prod.fst he
    have he₂ : b+d=bottom K + bottom L + (t+u) := congrArg Prod.snd he
    have hb : b - bottom K ∈ Icc 0 (ht K) := height_mem ha
    have hd : d - bottom L ∈ Icc 0 (ht L) := height_mem hc
    have hm : b = bottom K + t ∧ d = bottom L + u := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;>
        linarith [hb.1,hb.2,hd.1,hd.2]
    rw [hm.1] at ha
    rw [hm.2] at hc
    exact ⟨a,ha,c,hc,he₁⟩
  · rintro ⟨a,ha,c,hc,rfl⟩
    refine ⟨(a,bottom K+t),ha,(c,bottom L+u),hc,?_⟩
    ext
    · rfl
    · simp only [Prod.snd_add]
      ring

theorem bounds {K : K2} {t : ℝ} (h : t ∈ Icc 0 (ht K)) : lower K t ≤ upper K t :=
  lower_le (upper_mem h)

theorem extreme_length (h : (t = 0 ∧ u = 0) ∨ (t = ht K ∧ u = ht L)) :
    volume.real (level (K+L) (t+u)) = volume.real (level K t) + volume.real (level L u) := by
  obtain ⟨ht',hu⟩ : t ∈ Icc 0 (ht K) ∧ u ∈ Icc 0 (ht L) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ht_nonneg]
  rw [extreme_add h,level_length ht',level_length hu,level_eq ht',level_eq hu,
    Icc_add_Icc (bounds ht') (bounds hu),Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr (add_le_add (bounds ht') (bounds hu)))]
  ring

theorem faceLength_add (K L : K2) : faceLength (K+L) = faceLength K + faceLength L := by
  have h₁ := extreme_length (K := K) (L := L) (Or.inl ⟨rfl,rfl⟩)
  rw [zero_add] at h₁
  have h₂ := extreme_length (K := K) (L := L) (Or.inr ⟨rfl,rfl⟩)
  rw [faceLength,faceLength,faceLength,height_add,h₁,h₂]
  ring

end HeineShephard.Sections
