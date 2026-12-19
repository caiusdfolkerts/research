module

public import HeineShephard.Spectral.Normalized
public import HeineShephard.Spectral.Correlation

/-!
# Young's inequality for the noncompact smoothed densities in Section 5.2

The weighted Cauchy–Schwarz argument works for arbitrary real representatives.
The integrability assertion is part of the result, since an integral with a
nonintegrable integrand would otherwise have value zero.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter

namespace HeineShephard.Scaling
open Spectral

variable {a : ℝ} {f g : ℝ → ℝ}

theorem sqNorm_mirror (f : ℝ → ℝ) : sqNorm (mirror f) = sqNorm f :=
  integral_neg_eq_self (fun x => (f x)^2) volume

theorem mirror_unit (hf : UnitProfile a f) : UnitProfile a (mirror f) := by
  have hw := (unit_mem hf).mirror_box
  exact ⟨hw.mem, ae_negate hf.2.1, hw.supp, (sqNorm_mirror f).trans hf.2.2.2⟩

theorem conv_nonneg (hf : ∀ᵐ x, 0 ≤ f x) (hg : ∀ᵐ x, 0 ≤ g x) (x : ℝ) :
    0 ≤ conv f g x := by
  apply integral_nonneg_of_ae
  filter_upwards [hf, ae_reflect hg x] with y hy hz using mul_nonneg hy hz

theorem conv_L1 (hif : Integrable f) (hig : Integrable g) : Integrable (conv f g) :=
  hif.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hig

theorem integral_conv (hif : Integrable f) (hig : Integrable g) :
    (∫ x, conv f g x) = (∫ x, f x) * (∫ x, g x) :=
  integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hif hig

private theorem young_pointwise (hf : MemLp f 2 volume) (hig : Integrable g) :
    ∀ᵐ x, conv f g x ^ 2 ≤ conv (fun y => f y ^ 2) (fun y => |g y|) x * (∫ y, |g y|) := by
  have he := hf.integrable_sq.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hig.abs
  filter_upwards [he] with x hx
  let u := fun y => Real.sqrt |g (x-y)|
  have hu : (fun y => u y ^ 2) = fun y => |g (x-y)| := by
    funext y
    exact Real.sq_sqrt (abs_nonneg _)
  have hm : MemLp u 2 volume := by
    have h := (hig.abs.comp_sub_left x)
    refine (memLp_two_iff_integrable_sq (f := u)
      (Real.continuous_sqrt.comp_aestronglyMeasurable h.aestronglyMeasurable)).mpr ?_
    rw [hu]
    exact h
  have hv : MemLp (fun y => |f y| * u y) 2 volume := by
    refine (memLp_two_iff_integrable_sq
      ((continuous_abs.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul hm.aestronglyMeasurable)).mpr ?_
    simp only [Pi.mul_apply, mul_pow, sq_abs, u, Real.sq_sqrt (abs_nonneg _)]
    exact hx
  have hs := product_bound hv hm
  have hb := pow_le_pow_left₀ (abs_nonneg _) (conv_abs_le f g x) 2
  rw [sq_abs] at hb
  apply hb.trans
  have hq : sqNorm u = ∫ y, |g y| := by
    rw [sqNorm,hu]
    exact integral_sub_left_eq_self (fun y => |g y|) volume x
  rw [hq] at hs
  simpa only [product, sqNorm, conv, mul_assoc, ← sq, mul_pow, sq_abs, u,
    Real.sq_sqrt (abs_nonneg _)] using hs


theorem conv_mem (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hig : Integrable g) :
    MemLp (conv f g) 2 volume := by
  have ha : AEStronglyMeasurable (conv f g) volume :=
    hf.aestronglyMeasurable.convolution (ContinuousLinearMap.mul ℝ ℝ) hg.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq ha).mpr
    (((conv_L1 hf.integrable_sq hig.abs).mul_const (∫ y, |g y|)).mono' (by fun_prop) ?_)
  filter_upwards [young_pointwise hf hig] with x h
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact h

theorem young (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hig : Integrable g) :
    sqNorm (conv f g) ≤ sqNorm f * (∫ x, |g x|)^2 := by
  have h := integral_mono_ae (conv_mem hf hg hig).integrable_sq
    ((conv_L1 hf.integrable_sq hig.abs).mul_const (∫ y, |g y|)) (young_pointwise hf hig)
  rw [integral_mul_const, integral_conv hf.integrable_sq hig.abs, mul_assoc, ← sq] at h
  exact h

end HeineShephard.Scaling

