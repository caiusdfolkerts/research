module

public import HeineShephard.Arithmetic.SeriesSupport

/-! Directional widths of compact convex sets. -/

@[expose] public section
noncomputable section

open VolumePolynomials VolumePolynomials.BodySupport
open MixedVolume.SeriesSupport
open MeasureTheory

namespace HeineShephard.Arithmetic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional width, with no normalization of the covector. -/
def breadth (K : ConvexBody E) (l : E →L[ℝ] ℝ) : ℝ := support K l + support K (-l)

theorem sub_le_breadth (K : ConvexBody E) (l : E →L[ℝ] ℝ)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    l x - l y ≤ breadth K l := by
  rw [breadth, sub_eq_add_neg]
  exact add_le_add (le_support K l hx) (le_support K (-l) hy)

theorem breadth_nonneg (K : ConvexBody E) (l : E →L[ℝ] ℝ) :
    0 ≤ breadth K l := by
  obtain ⟨x, hx⟩ := K.nonempty
  simpa using sub_le_breadth K l hx hx

theorem exists_breadth (K : ConvexBody E) (l : E →L[ℝ] ℝ) :
    ∃ x ∈ K, ∃ y ∈ K, l x - l y = breadth K l := by
  obtain ⟨x, hx, ex⟩ := exists_support K l
  obtain ⟨y, hy, ey⟩ := exists_support K (-l)
  refine ⟨x, hx, y, hy, ?_⟩
  rw [breadth, ← ex, ← ey, sub_eq_add_neg]; rfl

theorem breadth_le (K : ConvexBody E) (l : E →L[ℝ] ℝ)
    {c : ℝ} (hc : ∀ x ∈ K, ∀ y ∈ K, l x - l y ≤ c) :
    breadth K l ≤ c := by
  obtain ⟨x, hx, y, hy, h⟩ := exists_breadth K l
  exact h ▸ hc x hx y hy

theorem breadth_image (K : ConvexBody E) (l : E →L[ℝ] ℝ) :
    l '' (K : Set E) = Set.Icc (-support K (-l)) (support K l) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨?_, le_support K l hx⟩
    exact neg_le.mp (le_support K (-l) hx)
  · obtain ⟨x, hx, ex⟩ := exists_support K l
    obtain ⟨y, hy, ey⟩ := exists_support K (-l)
    have H : Convex ℝ (l '' (K : Set E)) := K.convex.linear_image l.toLinearMap
    exact H.ordConnected.out ⟨y, hy, by rw [← ey]; simp⟩ ⟨x, hx, ex⟩

theorem breadth_volume (K : ConvexBody E) (l : E →L[ℝ] ℝ) :
    volume.real (l '' (K : Set E)) = breadth K l := by
  rw [breadth_image, Real.volume_real_Icc, sub_eq_add_neg, neg_neg]
  exact max_eq_left (breadth_nonneg K l)

theorem breadth_bound (K : ConvexBody E) (l : E →L[ℝ] ℝ) :
    breadth K l ≤ 2 * dist K 0 * ‖l‖ := by
  have h := support_le_add_norm_mul_dist K 0 l
  have h' := support_le_add_norm_mul_dist K 0 (-l)
  rw [support_zero] at h
  rw [support_zero, norm_neg] at h'
  unfold breadth
  linarith

theorem breadth_subadd (K : ConvexBody E) (l r : E →L[ℝ] ℝ) :
    breadth K (l + r) ≤ breadth K l + breadth K r := by
  apply breadth_le
  intro x hx y hy
  simp only [add_apply]
  linarith [sub_le_breadth K l hx hy, sub_le_breadth K r hx hy]

@[simp] theorem breadth_neg (K : ConvexBody E) (l : E →L[ℝ] ℝ) :
    breadth K (-l) = breadth K l := by
  rw [breadth, neg_neg, breadth, add_comm]

theorem breadth_scale_pos (K : ConvexBody E) (l : E →L[ℝ] ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    breadth K (r • l) = r * breadth K l := by
  apply le_antisymm
  · apply breadth_le
    intro x hx y hy
    simp only [smul_apply, smul_eq_mul, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_breadth K l hx hy) hr
  · obtain ⟨x, hx, y, hy, h⟩ := exists_breadth K l
    rw [← h, mul_sub]
    exact sub_le_breadth K (r • l) hx hy

theorem breadth_scale (K : ConvexBody E) (l : E →L[ℝ] ℝ) (r : ℝ) :
    breadth K (r • l) = |r| * breadth K l := by
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h, breadth_scale_pos _ _ h]
  · rw [abs_of_nonpos h, ← breadth_scale_pos _ _ (neg_nonneg.mpr h), show -r • l = -(r • l) from neg_smul r l, breadth_neg]

theorem breadth_add (K L : ConvexBody E) (l : E →L[ℝ] ℝ) :
    breadth (K + L) l = breadth K l + breadth L l := by
  simp only [breadth, support_add]
  ring

theorem breadth_smul (K : ConvexBody E) (l : E →L[ℝ] ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    breadth (r • K) l = r * breadth K l := by
  simp only [breadth, support_smul _ _ hr, mul_add]

theorem breadth_sum {κ : Type*} (q : Finset κ) (K : κ → ConvexBody E)
    (l : E →L[ℝ] ℝ) :
    breadth (∑ j ∈ q, K j) l = ∑ j ∈ q, breadth (K j) l := by
  simp only [breadth, support_sum, Finset.sum_add_distrib]

@[simp] theorem breadth_translate (K : ConvexBody E) (p : E) (l : E →L[ℝ] ℝ) :
    breadth (translateBody p K) l = breadth K l := by
  simp only [breadth, support_translate, neg_apply]
  ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem breadth_map (K : ConvexBody E) (f : E →L[ℝ] F) (l : F →L[ℝ] ℝ) :
    breadth (mapBody f K) l = breadth K (l.comp f) := by
  simp only [breadth, support_map]
  rfl

end HeineShephard.Arithmetic
