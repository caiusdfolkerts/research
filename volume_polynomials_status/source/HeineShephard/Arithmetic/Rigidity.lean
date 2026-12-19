module

public import HeineShephard.Arithmetic.Polar
public import VolumePolynomials.PlanarComparison
public import VolumePolynomials.MinkowskiFunctional

/-! Equality in the planar Brunn–Minkowski theorem, including a
cancellation form which does not require both sums to be full-dimensional. -/

@[expose] public section
noncomputable section

open VolumePolynomials VolumePolynomials.BodySupport
open MixedVolume.SeriesSupport
open MeasureTheory
open scoped Pointwise

namespace HeineShephard.Arithmetic

theorem polar_rigidity {K L : K2} (hK : 0 < area K)
    (h₁ : polar K K = polar L K) (h₂ : polar K L = polar L L) :
    ∃ v, L = translateBody v K := by
  rw [polar_comm L K, polar_self] at h₁
  rw [polar_self] at h₂
  have hA : area L = area K := by linarith
  have hS : area (K + L) = 4 * area K := by rw [area_plus]; linarith
  obtain ⟨v,hv⟩ := equal_area_translates K.convex K.isCompact L.convex L.isCompact
    hK hA hS
  exact ⟨v, ConvexBody.ext (by rw [coe_translateBody, hv])⟩

theorem cancel_translation {K L U : K2} {v : P2}
    (h : L+U = translateBody v (K+U)) : L = translateBody v K := by
  apply MixedVolume.SeriesSupport.ext
  intro l
  have hs := congrArg (fun B => support B l) h
  simp only [support_translate, BodySupport.support_add] at hs ⊢
  linarith

/-- A common positive-area summand rules out the exceptional parallel
segment case. Cancellation holds exactly at the level of support functions. -/
theorem polar_rigidity_anchor {K L U : K2} (hU : 0 < area U)
    (h₁ : polar K K = polar L K) (h₂ : polar K L = polar L L)
    (h₃ : polar K U = polar L U) :
    ∃ v, L = translateBody v K := by
  have h : 0 < area (K+U) := by
    rw [area_plus]
    exact add_pos_of_nonneg_of_pos (add_nonneg (area_nonneg _) (polar_nonneg _ _)) hU
  obtain ⟨v,hv⟩ := polar_rigidity (L := L+U) h
    (by simp only [polar_add_left, polar_add_right, h₁, h₃])
    (by simp only [polar_add_left, polar_add_right, h₂, h₃])
  exact ⟨v,cancel_translation hv⟩

end HeineShephard.Arithmetic
