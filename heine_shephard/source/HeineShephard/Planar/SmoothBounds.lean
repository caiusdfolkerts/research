module

public import HeineShephard.Planar.SmoothScales

/-! Quantitative mass and convolution estimates at one smoothing scale. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Real Scaling Spectral

variable {a b e f L δ C : ℝ} {n : ℕ}

theorem square_with_tail {z r q : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z) (hC : 1 ≤ C) (hc : z ≤ C)
    (hd : δ ∈ Icc 0 1) (hq : 0 ≤ q) (h : q ≤ √r * (√z + δ)) :
    q^2 ≤ r * (z + (2*C+1)*δ) := by
  have hs : √z ≤ C := Real.sqrt_le_iff.2 ⟨by linarith,by nlinarith⟩
  refine (pow_le_pow_left₀ hq h 2).trans ?_
  rw [mul_pow,Real.sq_sqrt hr]
  exact mul_le_mul_of_nonneg_left (by nlinarith [Real.sq_sqrt hz,hd.1,hd.2]) hr

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem Allowed.mass_bound (h : Allowed μ) (hu : scalar μ ≤ e)
    (he : 0 < e) (hL : 0 < L) (ha : 0 < a)
    (hd : δ ∈ Icc 0 1) (ht : TailBound a e L δ n) (hC : 1 ≤ C) (hc : a ≤ C) :
    μ.real univ ^ 2 ≤ e*L * (a * retained μ e n / 2 + (2*C+1)*δ) := by
  have hx := retained_nonneg μ he n
  have hxo := retained_le_one μ he hu n
  refine square_with_tail (by positivity) (by positivity) hC
    (by nlinarith) hd measureReal_nonneg ?_
  have hoi := ht μ inferInstance h
  simp_rw [abs_of_nonneg (profile_pos μ n _)] at hoi
  have hi := (truncate_mem (a*L) (profile_mem μ n)).mean_bound
    (by have := mul_pos ha hL; linarith)
  rw [integral_indicator measurableSet_Icc] at hi
  rw [← profile_mass μ n, ← integral_add_compl measurableSet_Icc (profile_int μ n),
    mul_add,mul_comm _ δ]
  refine add_le_add ?_ hoi
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  refine hi.trans ?_
  have hp : 0 ≤ a*L - -(a*L) := by have := mul_pos ha hL; linarith
  refine (mul_le_mul_of_nonneg_left (truncate_sq _ (profile_mem μ n)) hp).trans_eq ?_
  rw [profile_sq,retained_eq μ he]
  ring

theorem tail_product_le (he : 0 < e) (hf : 0 < f) (hL : 0 < L) (hd : 0 ≤ δ)
    (ht : TailBound a e L δ n) (h : Allowed μ) (hv : scalar ν ≤ f) :
    (∫ x in (Icc (-(a*L)) (a*L))ᶜ, |profile μ n x|) * √(sqNorm (profile ν n)) ≤
      √(e*f*L) * (δ / 2) := by
  have hf' : sqNorm (profile ν n) ≤ f / 4 := by
    rw [profile_sq]
    exact div_le_div_of_nonneg_right ((smooth_decreasing ν n).trans hv) (by norm_num)
  refine (mul_le_mul (ht μ inferInstance h) (Real.sqrt_le_sqrt hf')
    (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_assoc,← Real.sqrt_mul (by positivity),
    show e*L*(f/4) = e*f*L / (2:ℝ)^2 by ring,
    Real.sqrt_div (by positivity),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem profile_conv_bound (h : Allowed μ) (g : Allowed ν) (hu : scalar μ ≤ e) (hv : scalar ν ≤ f)
    (he : 0 < e) (hf : 0 < f) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (hd : δ ∈ Icc 0 1) (ht : TailBound a e L δ n) (hs : TailBound b f L δ n)
    (hC : 1 ≤ C) (hc : Λ a b ≤ C) :
    scalar (smoothMeasure (μ ∗ ν) (2*n+1)) ≤
      e*f*L * (Λ a b * retained μ e n * retained ν f n / 4 + 4*(2*C+1)*δ) := by
  let z := Λ a b * retained μ e n * retained ν f n / 16
  have hΛ := Λ_nonneg ha hb
  have hx := retained_nonneg μ he n
  have hy := retained_nonneg ν hf n
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ C := by
    have hx' := mul_le_of_le_one_right hΛ (retained_le_one μ he hu n)
    have hy' := mul_le_of_le_one_right (mul_nonneg hΛ hx) (retained_le_one ν hf hv n)
    unfold z
    linarith
  have hq := conv_tail (mul_pos ha hL) (mul_pos hb hL)
    (profile_mem μ n) (profile_mem ν n) (profile_int μ n) (profile_int ν n)
  let q := sqNorm (conv (profile μ n) (profile ν n))
  have h' : √q ≤ √(e*f*L) * (√z + δ) := by
    have hl := tail_product_le he hf hL hd.1 ht h hv
    have hr := tail_product_le hf he hL hd.1 hs g hu
    rw [mul_comm f e] at hr
    refine (hq.trans (add_le_add (add_le_add le_rfl hl) hr)).trans_eq ?_
    rw [mul_comm a L,mul_comm b L,Λ_hom ha hb hL,profile_sq,profile_sq,
      retained_eq μ he,retained_eq ν hf,
      show L * Λ a b * (e * retained μ e n / 4) * (f * retained ν f n / 4) =
        e*f*L*z by unfold z; ring,
      Real.sqrt_mul (by positivity)]
    ring
  have hc' := square_with_tail (by positivity) hz hC hz' hd (Real.sqrt_nonneg q) h'
  rw [Real.sq_sqrt (sqNorm_nonneg _)] at hc'
  rw [← profile_conv_sq]
  refine (mul_le_mul_of_nonneg_left hc' (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  unfold z
  ring

end HeineShephard.Interaction
