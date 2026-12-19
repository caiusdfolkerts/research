module

public import HeineShephard.Spectral.Positive

/-! A strict version of the paired comparison. A nonempty interval
of strict inequalities suffices. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory

namespace HeineShephard.Spectral

variable {q r a x y l k : ℝ} {u v : ℝ → ℝ}

theorem integral_lt_on_strip (hu : Integrable u) (hv : Integrable v)
    (hn : ∀ᵐ t : ℝ, u t ≤ v t) (hl : l < k) (hp : ∀ t ∈ Ioo l k, u t < v t) :
    (∫ t, u t) < ∫ t, v t := by
  rw [← sub_pos,← integral_sub hv hu]
  have h₀ : 0 ≤ᵐ[volume] (fun t => v t - u t) := hn.mono fun _ h => sub_nonneg.mpr h
  rw [integral_pos_iff_support_of_nonneg_ae h₀ (hv.sub hu)]
  apply ((Measure.measure_Ioo_pos volume).mpr hl).trans_le
  exact measure_mono (fun t ht => (sub_pos.mpr (hp t ht)).ne')

theorem strict_convolution (hu : Unimodal 0 u) (hv : Unimodal 0 v)
    (hm : MemLp u 2 volume) (hn : MemLp v 2 volume)
    (hx : 0 ≤ x) (hxy : x < y) (hl : l < k)
    (hp : ∀ t ∈ Ioo l k, 0 < (u t - u (x+y-t)) * (v (x-t) - v (y-t))) :
    conv u v y < conv u v x := by
  have hs : (x-(0+0))^2 ≤ (y-(0+0))^2 := by simp; nlinarith
  have hc := hu.ae.comparison hv.ae hs (show x+y = x+y-2*0 by ring)
  have hi := reflected_integrable (conv_integrable hm hn x) (x+y)
  have hj := reflected_integrable (conv_integrable hm hn y) (x+y)
  have ht : 2 * conv u v y < 2 * conv u v x := by
    rw [conv,conv,← integral_reflected (conv_integrable hm hn y) (x+y),
      ← integral_reflected (conv_integrable hm hn x) (x+y)]
    apply integral_lt_on_strip hj hi hc hl
    intro t ht
    rw [show y-(x+y-t) = -(x-t) by ring,show x-(x+y-t) = -(y-t) by ring,
      hv.even (x-t),hv.even (y-t)]
    linarith only [hp t ht]
  exact (mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<2)).mp ht

theorem UnitEquation.kernel_shape (hu : UnitEquation q r u v) :
    Unimodal 0 (conv u u) := by
  simpa only [zero_add] using hu.shape.ae.convolve hu.shape.ae hu.unit.1 hu.unit.1

theorem UnitEquation.kernel_strict (hu : UnitEquation q r u v) (hv : UnitEquation q a v u)
    (hq : 0 < q) : StrictAntiOn (conv u u) (Icc 0 (2*r)) := by
  intro x hx y hy hxy
  apply strict_convolution hu.shape hu.shape hu.unit.1 hu.unit.1 hx.1 hxy
    (show x-r < y-r by linarith)
  intro t ht
  have ht₁ := ht.1
  have ht₂ := ht.2
  have h₁ := hu.positive hv hq t (by constructor <;> linarith [hx.1,hy.2])
  have h₂ := hu.positive hv hq (x-t) (by constructor <;> linarith [hx.1,hy.2])
  have h₃ := hu.support (x+y-t) (fun h => by linarith [h.2,hx.1])
  have h₄ := hu.support (y-t) (fun h => by linarith [h.2])
  rw [h₃,h₄,sub_zero,sub_zero]
  exact mul_pos h₁ h₂

theorem Unimodal.abs_eq (hu : Unimodal 0 u) (x : ℝ) : u |x| = u x := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  rw [abs_of_nonpos hx,hu.even x]

theorem UnitEquation.kernel_radial (hu : UnitEquation q r u v) (hv : UnitEquation q a v u)
    (hq : 0 < q) (hxy : |x| < |y|) (hy : |y| ≤ 2*r) : conv u u y < conv u u x := by
  rw [← hu.kernel_shape.abs_eq y,← hu.kernel_shape.abs_eq x]
  exact hu.kernel_strict hv hq ⟨abs_nonneg _,hxy.le.trans hy⟩ ⟨abs_nonneg _,hy⟩ hxy

end HeineShephard.Spectral
