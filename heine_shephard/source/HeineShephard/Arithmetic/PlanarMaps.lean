module

public import HeineShephard.Arithmetic.Polar

/-! Elementary planar linear maps and centered segments used in the
projection formulas. -/

@[expose] public section
noncomputable section

open VolumePolynomials VolumePolynomials.BodySupport
open MeasureTheory
open scoped Pointwise

namespace HeineShephard.Arithmetic

def xAxis : L2 := ContinuousLinearMap.fst ℝ ℝ ℝ
def yAxis : L2 := ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem xAxis_apply (x : P2) : xAxis x = x.1 := rfl
@[simp] theorem yAxis_apply (x : P2) : yAxis x = x.2 := rfl

def ht (K : K2) : ℝ := breadth K yAxis

theorem ht_nonneg (K : K2) : 0 ≤ ht K := breadth_nonneg _ _

theorem ht_volume (K : K2) : volume.real (Prod.snd '' (K : Set P2)) = ht K :=
  breadth_volume K yAxis

def tilt (a b : ℝ) : P2 →L[ℝ] P2 where
  toFun x := (x.1 + a * x.2, b * x.2)
  map_add' x y := by ext <;> simp [mul_add, add_assoc, add_left_comm]
  map_smul' r x := by ext <;> simp [mul_add, mul_left_comm]
  cont := by fun_prop

@[simp] theorem tilt_apply (a b : ℝ) (x : P2) :
    tilt a b x = (x.1 + a * x.2, b * x.2) := rfl

theorem tilt_det (a b : ℝ) : LinearMap.det (tilt a b).toLinearMap = b := by
  have h : (tilt a b).toLinearMap = PlanarExtrusion.frameMap (1,0) (a,b) := by
    ext <;> simp [PlanarExtrusion.frameMap, mul_comm]
  rw [h, PlanarExtrusion.frameMap_det]
  simp [PlanarExtrusion.determinant]

theorem tilt_comp (a b c d : ℝ) :
    (tilt a b).comp (tilt c d) = tilt (c+a*d) (b*d) := by
  ext <;> simp

@[simp] theorem tilt_id : tilt 0 1 = ContinuousLinearMap.id ℝ P2 := by
  ext <;> simp

theorem area_tilt (K : K2) (a b : ℝ) :
    area (mapBody (tilt a b) K) = |b| * area K := by
  rw [area_map, tilt_det]

theorem polar_tilt (K L : K2) (a b : ℝ) :
    polar (mapBody (tilt a b) K) (mapBody (tilt a b) L) = |b| * polar K L := by
  rw [polar_map, tilt_det]

theorem ht_tilt (K : K2) (a b : ℝ) :
    ht (mapBody (tilt a b) K) = |b| * ht K := by
  rw [ht, ht, breadth_map, ← breadth_scale]
  rfl

theorem support_bar (v : P2) (l : L2) :
    support (bar v) l = |l v| / 2 := by
  obtain ⟨x,hx,ex⟩ := exists_support (bar v) l
  apply le_antisymm
  · rw [← ex]
    obtain ⟨t,ht,rfl⟩ := bar_mem.mp hx
    rw [map_smul, smul_eq_mul]
    have hs : |t| ≤ 1/2 := abs_le.mpr ht
    apply (le_abs_self _).trans
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg (l v))]
  · by_cases h : 0 ≤ l v
    · have hx' := le_support (bar v) l (bar_mem.mpr
        ⟨1/2, by constructor <;> norm_num, rfl⟩)
      rw [map_smul, smul_eq_mul] at hx'
      rw [abs_of_nonneg h]
      linarith
    · have hx' := le_support (bar v) l (bar_mem.mpr
        ⟨-(1/2), by constructor <;> norm_num, rfl⟩)
      rw [map_smul, smul_eq_mul] at hx'
      rw [abs_of_neg (lt_of_not_ge h)]
      linarith

theorem breadth_bar (v : P2) (l : L2) : breadth (bar v) l = |l v| := by
  rw [breadth, support_bar, support_bar, neg_apply, abs_neg]
  ring

theorem bar_scale (r : ℝ) (v : P2) : bar (r • v) = |r| • bar v := by
  apply MixedVolume.SeriesSupport.ext
  intro l
  rw [MixedVolume.SeriesSupport.support_smul _ _ (abs_nonneg _), support_bar, support_bar,
    map_smul, smul_eq_mul, abs_mul]
  ring

theorem bar_inside {K : K2} {p q : P2} (hp : p ∈ K) (hq : q ∈ K) :
    ((translateBody ((1/2:ℝ) • (p+q)) (bar (p-q))) : Set P2) ⊆ K := by
  rw [coe_translateBody]
  rintro x ⟨y,hy,rfl⟩
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := bar_mem.mp hy
  have he := K.convex hp hq (show 0 ≤ 1/2+t by linarith)
    (show 0 ≤ 1/2-t by linarith) (by ring)
  change (1/2:ℝ) • (p+q) +ᵥ (t • (p-q)) ∈ K
  rw [vadd_eq_add, show (1/2:ℝ) • (p+q) + t • (p-q) =
    (1/2+t) • p + (1/2-t) • q by module]
  exact he

theorem polar_endpoint {K : K2} {p q : P2} (hp : p ∈ K) (hq : q ∈ K) (L : K2) :
    breadth L (detDir (p-q)) ≤ polar K L := by
  have h := polar_mono_left (bar_inside hp hq) L
  rwa [polar_translate_left, bar_polar] at h

end HeineShephard.Arithmetic
