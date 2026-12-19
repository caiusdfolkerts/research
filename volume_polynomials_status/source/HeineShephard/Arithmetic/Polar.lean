module

public import HeineShephard.Arithmetic.Breadth
public import VolumePolynomials.PlanarCornerInequality

/-! The polarized area, normalized as the coefficient of the product
of the two variables. -/

@[expose] public section
noncomputable section

open VolumePolynomials VolumePolynomials.PlanarMixedForm
open MeasureTheory
open scoped Pointwise

namespace HeineShephard.Arithmetic

abbrev P2 := ℝ × ℝ
abbrev K2 := ConvexBody P2
abbrev L2 := P2 →L[ℝ] ℝ

def area (K : K2) : ℝ := volume.real (K : Set P2)
def polar (K L : K2) : ℝ := 2 * mixedArea volume K L
abbrev bar (v : P2) : K2 := PlanarCorner.segmentBody v

theorem area_nonneg (K : K2) : 0 ≤ area K := measureReal_nonneg

theorem polar_nonneg (K L : K2) : 0 ≤ polar K L :=
  mul_nonneg (by norm_num) (mixedArea_nonnegative volume _ _)

theorem polar_self (K : K2) : polar K K = 2 * area K := by
  rw [polar, mixedArea_diagonal _ PlanarCorner.plane_finrank]; rfl

theorem area_plus (K L : K2) : area (K+L) = area K + polar K L + area L :=
  area_add volume PlanarCorner.plane_finrank K L

theorem polar_comm (K L : K2) : polar K L = polar L K := by
  rw [polar, polar, mixedArea_symm]

theorem polar_add_left (K L U : K2) : polar (K+L) U = polar K U + polar L U := by
  simp only [polar, mixedArea_add_left, mul_add]

theorem polar_add_right (K L U : K2) : polar K (L+U) = polar K L + polar K U := by
  simp only [polar, mixedArea_add_right, mul_add]

theorem polar_smul_left (K L : K2) {r : ℝ} (hr : 0 ≤ r) :
    polar (r • K) L = r * polar K L := by
  rw [polar, mixedArea_smul_left _ _ _ hr, polar]
  ring

theorem polar_smul_right (K L : K2) {r : ℝ} (hr : 0 ≤ r) :
    polar K (r • L) = r * polar K L := by
  rw [polar, mixedArea_smul_right _ _ _ hr, polar]
  ring

theorem polar_sum_left {ι : Type*} (s : Finset ι) (K : ι → K2) (L : K2) :
    polar (∑ i ∈ s, K i) L = ∑ i ∈ s, polar (K i) L := by
  simp only [polar, mixedArea_sum_left, Finset.mul_sum]

theorem polar_sum_right {ι : Type*} (s : Finset ι) (K : K2) (L : ι → K2) :
    polar K (∑ i ∈ s, L i) = ∑ i ∈ s, polar K (L i) := by
  simp only [polar, mixedArea_sum_right, Finset.mul_sum]

@[simp] theorem polar_translate_right (K L : K2) (v : P2) :
    polar K (translateBody v L) = polar K L := by
  simp only [polar, mixedArea_translate_right]

@[simp] theorem polar_translate_left (K L : K2) (v : P2) :
    polar (translateBody v K) L = polar K L := by
  rw [polar_comm, polar_translate_right, polar_comm]

@[simp] theorem polar_zero_left (K : K2) : polar 0 K = 0 := by simp [polar]
@[simp] theorem polar_zero_right (K : K2) : polar K 0 = 0 := by simp [polar]

@[simp] theorem area_translate (K : K2) (v : P2) :
    area (translateBody v K) = area K := by
  have h := polar_self (translateBody v K)
  rw [polar_translate_left, polar_translate_right, polar_self] at h
  linarith

theorem area_scale (K : K2) {r : ℝ} (hr : 0 ≤ r) : area (r • K) = r^2 * area K := by
  have h := polar_self (r • K)
  rw [polar_smul_left _ _ hr, polar_smul_right _ _ hr, polar_self] at h
  linarith

theorem area_mono {K L : K2} (h : (K : Set P2) ⊆ L) : area K ≤ area L :=
  measureReal_mono h L.isCompact.measure_lt_top.ne

theorem polar_mono_left {K L : K2} (h : (K : Set P2) ⊆ L) (U : K2) :
    polar K U ≤ polar L U := by
  by_contra! hn
  let t := (area L + 1)/(polar K U - polar L U)
  have ht : 0 < t := div_pos (by linarith [area_nonneg L]) (sub_pos.mpr hn)
  have he : t * (polar K U - polar L U) = area L + 1 :=
    div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hn))
  have hsub : ((K + t • U : K2) : Set P2) ⊆ (L + t • U : K2) := by
    rw [ConvexBody.coe_add, ConvexBody.coe_add]
    exact Set.add_subset_add h (Set.Subset.refl _)
  have hc := area_mono hsub
  rw [area_plus, area_plus, polar_smul_right _ _ ht.le, polar_smul_right _ _ ht.le] at hc
  linarith [area_nonneg K]

theorem polar_mono_right {K L : K2} (h : (K : Set P2) ⊆ L) (U : K2) :
    polar U K ≤ polar U L := by
  rw [polar_comm U K, polar_comm U L]
  exact polar_mono_left h U

theorem area_map (f : P2 →L[ℝ] P2) (K : K2) :
    area (mapBody f K) = |LinearMap.det f.toLinearMap| * area K :=
  PlanarExtrusion.area_image_linear f.toLinearMap _

theorem polar_map (f : P2 →L[ℝ] P2) (K L : K2) :
    polar (mapBody f K) (mapBody f L) = |LinearMap.det f.toLinearMap| * polar K L := by
  have h := area_map f (K + L)
  rw [mapBody_add, area_plus, area_map, area_map, area_plus] at h
  linarith

def detDir (v : P2) : L2 :=
  (PlanarExtrusion.determinantMap v).toContinuousLinearMap

@[simp] theorem detDir_apply (v x : P2) : detDir v x = v.1 * x.2 - v.2 * x.1 := rfl

theorem polar_bar (K : K2) (v : P2) : polar K (bar v) = breadth K (detDir v) := by
  rw [← breadth_volume]
  exact PlanarCorner.twice_mixedArea_segment K v

theorem bar_polar (K : K2) (v : P2) : polar (bar v) K = breadth K (detDir v) := by
  rw [polar_comm, polar_bar]

theorem polar_bars (v w : P2) : polar (bar v) (bar w) = |v.1 * w.2 - v.2 * w.1| := by
  rw [bar_polar, ← breadth_volume]
  exact PlanarExtrusion.length_determinant_centeredSegment v w

@[simp] theorem area_bar (v : P2) : area (bar v) = 0 := PlanarCorner.area_segmentBody v

theorem bar_mem {v x : P2} :
    x ∈ bar v ↔ ∃ t ∈ Set.Icc (-(1/2:ℝ)) (1/2), t • v = x := Iff.rfl

theorem bar_map (f : P2 →L[ℝ] P2) (v : P2) : mapBody f (bar v) = bar (f v) := by
  apply ConvexBody.ext
  rw [coe_mapBody]
  change f '' ((fun t : ℝ => t • v) '' _) = (fun t : ℝ => t • f v) '' _
  rw [Set.image_image]
  simp only [map_smul]

end HeineShephard.Arithmetic
