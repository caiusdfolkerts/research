module

public import HeineShephard.Factor.Profiles
public import Mathlib.Analysis.Convolution

/-!
# Elementary laws of the real correlation kernel

The convolution vanishes off the sum interval. At the constant short
profile it is exactly the triangular kernel, including the endpoints.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral

open MeasureTheory Filter Set

theorem kernel_support (h : H) (x : ℝ) (hx : x ∉ Icc (-2 : ℝ) 2) : kernel h x = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [profile_support h,
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae (profile_support h)] with t ht hs
  by_cases hm : t ∈ box
  · have he : x - t ∉ box := by
      intro h'
      apply hx
      simp only [box, mem_Icc] at hm h' ⊢
      constructor <;> linarith
    exact mul_eq_zero_of_right _ (hs he)
  exact mul_eq_zero_of_left (ht hm) _

theorem kernel_even (h : H) (x : ℝ) : kernel h (-x) = kernel h x := by
  unfold kernel conv
  rw [← integral_neg_eq_self (fun t : ℝ => profile h t * profile h (-x - t))]
  refine integral_congr_ae ?_
  filter_upwards [profile_even h, (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae (profile_even h)]
    with t ht hs
  change profile h (-t) * profile h (-x - -t) = _
  rw [show -x - -t = -(x - t) by ring, ht]
  exact congrArg (profile h t * ·) hs

theorem kernel_integrable (h : H) : Integrable (kernel h) := by
  exact ((kernel_cont h).continuousOn.integrableOn_compact isCompact_Icc).integrable_of_forall_notMem_eq_zero
    (kernel_support h)

theorem integral_kernel (h : H) : (∫ x, kernel h x) = 2 := by
  have he : (∫ x, kernel h x) = (∫ x, profile h x) * ∫ x, profile h x :=
    integral_convolution (ContinuousLinearMap.mul ℝ ℝ) (profile_integrable h) (profile_integrable h)
  rw [he, integral_profile, Real.mul_self_sqrt (by norm_num)]

private theorem uniform_product (x t : ℝ) :
    uniform t * uniform (x - t) =
      (Icc (max (-1) (x - 1)) (min 1 (x + 1))).indicator (fun _ => (1 : ℝ) / 2) t := by
  have hc : t ∈ Icc (max (-1) (x - 1)) (min 1 (x + 1)) ↔ t ∈ box ∧ x - t ∈ box := by
    simp only [box, mem_Icc, max_le_iff, le_min_iff]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  by_cases h : t ∈ box <;> by_cases h' : x - t ∈ box <;>
    simp [uniform, indicator, hc, h, h', ← mul_inv, Real.mul_self_sqrt]

theorem kernel_triangle (x : ℝ) : kernel 0 x = max 0 (1 - |x| / 2) := by
  rw [kernel, conv_congr profile_zero_ae profile_zero_ae, conv]
  simp_rw [uniform_product]
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, smul_eq_mul]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, min_eq_left (by linarith : (1 : ℝ) ≤ x + 1),
      max_eq_right (by linarith : -1 ≤ x - 1)]
    simp only [max_def]; split_ifs <;> linarith
  · rw [abs_of_nonpos hx, min_eq_right (by linarith : x + 1 ≤ 1),
      max_eq_left (by linarith : x - 1 ≤ -1)]
    simp only [max_def]; split_ifs <;> linarith

end HeineShephard.Spectral
