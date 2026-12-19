module

public import HeineShephard.Planar.SmoothBounds

/-! The weighted minimum controls the energy outside the smoothed convolution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Real Scaling Spectral

variable {a b e f L δ C : ℝ} {n : ℕ}

theorem error_product {Y y y' p : ℝ} (hu : Y ≤ 1) (hy' : 0 ≤ y') (hy : y - y' ≤ δ)
    (hp : 0 ≤ p) (hp' : p ≤ C) (hC : 1 ≤ C) (hd : 0 ≤ δ) :
    (p + (2*C+1)*δ) * (Y-y') ≤ p * (Y-y) + (3*C+1)*δ := by
  have h₁ : p * (y-y') ≤ C*δ := by
    exact (mul_le_mul_of_nonneg_left hy hp).trans (mul_le_mul_of_nonneg_right hp' hd)
  have h₂ := mul_le_of_le_one_right (mul_nonneg (show 0 ≤ 2*C+1 by linarith) hd)
    (show Y-y' ≤ 1 by linarith)
  linarith

theorem weighted_loss {X Y x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ X) (hv : y ≤ Y) :
    min (a*x/2 * (Y-y)) (b*y/2 * (X-x)) ≤ Λ a b * (X*Y-x*y) / 4 := by
  let k := 2*a*b/(a+b)
  let t := min (a*x/2 * (Y-y)) (b*y/2 * (X-x))
  have hp : 0 ≤ k := by unfold k; positivity
  have h₁ := mul_le_mul_of_nonneg_left (show t ≤ a*x/2 * (Y-y) from min_le_left _ _) hb.le
  have h₂ := mul_le_mul_of_nonneg_left (show t ≤ b*y/2 * (X-x) from min_le_right _ _) ha.le
  calc
    t ≤ k * (x*(Y-y) + y*(X-x)) / 4 := by
      unfold k
      rw [div_mul_eq_mul_div,div_div,le_div_iff₀ (by positivity)]
      linarith
    _ ≤ k * (X*Y-x*y) / 4 := by
      have hm := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hp) (by norm_num)
    _ ≤ Λ a b * (X*Y-x*y) / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Λ_lower ha hb)
        (sub_nonneg.mpr (mul_le_mul hu hv hy (hx.trans hu)))) (by norm_num)

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem loss_product (h : Allowed μ) (hu : scalar μ ≤ e) (hv : scalar ν ≤ f)
    (he : 0 < e) (hf : 0 < f) (hL : 0 < L) (ha : 0 < a)
    (hd : δ ∈ Icc 0 1) (ht : TailBound a e L δ n)
    (hC : 1 ≤ C) (hc : a ≤ C)
    (hy : retained ν f n - retained ν f (2*n+1) ≤ δ) :
    scalar (μ ∗ ν) - scalar (smoothMeasure (μ ∗ ν) (2*n+1)) ≤
      e*f*L * (a * retained μ e n / 2 * (retained ν f 0 - retained ν f n) + (3*C+1)*δ) := by
  have hx := retained_nonneg μ he n
  have hx' := retained_le_one μ he hu n
  have h₁ := h.mass_bound hu he hL ha hd ht hC hc
  have h₂ := error_product (p := a * retained μ e n / 2)
    (retained_le_one ν hf hv 0) (retained_nonneg ν hf (2*n+1)) hy
    (by positivity) (by nlinarith) hC hd.1
  refine (smooth_loss μ ν (2*n+1)).trans ?_
  refine (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr
    (smooth_decreasing ν (2*n+1)))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ e*f*L))
  have hν : scalar ν = f * retained ν f 0 := retained_eq ν hf 0
  rw [hν,retained_eq ν hf]
  exact le_of_eq (by ring)

theorem loss_both (h : Allowed μ) (g : Allowed ν) (hu : scalar μ ≤ e) (hv : scalar ν ≤ f)
    (he : 0 < e) (hf : 0 < f) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (hd : δ ∈ Icc 0 1) (ht : TailBound a e L δ n) (hs : TailBound b f L δ n)
    (hC : 1 ≤ C) (hc : a ≤ C) (hc' : b ≤ C)
    (hx : retained μ e n - retained μ e (2*n+1) ≤ δ)
    (hy : retained ν f n - retained ν f (2*n+1) ≤ δ) :
    scalar (μ ∗ ν) - scalar (smoothMeasure (μ ∗ ν) (2*n+1)) ≤
      e*f*L * (Λ a b * (retained μ e 0 * retained ν f 0 - retained μ e n * retained ν f n)
                / 4 + (3*C+1)*δ) := by
  have hl := loss_product h hu hv he hf hL ha hd ht hC hc hy
  have hr := loss_product g hv hu hf he hL hb hd hs hC hc' hx
  rw [Measure.conv_comm ν μ, mul_comm f e] at hr
  have hm := weighted_loss ha hb (retained_nonneg μ he n) (retained_nonneg ν hf n)
    (retained_anti μ he (Nat.zero_le n)) (retained_anti ν hf (Nat.zero_le n))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_left hm _) (by positivity : 0 ≤ e*f*L))
  rw [← min_add_add_right, mul_min_of_nonneg _ _ (by positivity : 0 ≤ e*f*L)]
  exact le_min hl hr

end HeineShephard.Interaction
