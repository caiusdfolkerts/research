module

public import HeineShephard.Scaling.Young
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Passing between functions and measures under convolution -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal MeasureTheory

namespace HeineShephard.Scaling
open Spectral

variable {f g : ℝ → ℝ}

def density (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

theorem density_finite (hif : Integrable f) : IsFiniteMeasure (density f) := by
  apply isFiniteMeasure_withDensity
  have he := ofReal_integral_eq_lintegral_ofReal hif.abs
    (Eventually.of_forall fun x => abs_nonneg (f x))
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono ?_) (he ▸ ENNReal.ofReal_lt_top))
  exact fun x => ENNReal.ofReal_le_ofReal (le_abs_self _)

theorem density_integral (hif : Integrable f) (hf : ∀ᵐ x, 0 ≤ f x) (g : ℝ → ℝ) :
    (∫ x, g x ∂density f) = ∫ x, f x * g x := by
  rw [density, integral_withDensity_eq_integral_toReal_smul₀ hif.aemeasurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  rw [ENNReal.toReal_ofReal hx,smul_eq_mul]

theorem density_integrable (hif : Integrable f) (hf : ∀ᵐ x, 0 ≤ f x) :
    Integrable g (density f) ↔ Integrable (fun x => f x * g x) := by
  rw [density,integrable_withDensity_iff_integrable_smul₀' hif.aemeasurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [hf] with x hx
  rw [ENNReal.toReal_ofReal hx,smul_eq_mul]

theorem density_conv (hif : Integrable f) (hig : Integrable g)
    (hf : ∀ᵐ x, 0 ≤ f x) (hg : ∀ᵐ x, 0 ≤ g x) :
    density (conv f g) = density f ∗ density g := by
  have h₁ := hif.aemeasurable.ennreal_ofReal
  have h₂ := hig.aemeasurable.ennreal_ofReal
  rw [density,density,density, withDensity_congr_ae h₁.ae_eq_mk, withDensity_congr_ae h₂.ae_eq_mk,
    conv_withDensity_eq_lconvolution h₁.measurable_mk h₂.measurable_mk]
  apply withDensity_congr_ae
  filter_upwards [hif.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hig] with x hx
  have hi : Integrable (fun y => f y * g (x-y)) := hx
  have hp : ∀ᵐ y, 0 ≤ f y * g (x-y) := by
    filter_upwards [hf,ae_reflect hg x] with y hy h using mul_nonneg hy h
  rw [conv,ofReal_integral_eq_lintegral_ofReal hi hp,lconvolution_def]
  apply lintegral_congr_ae
  filter_upwards [h₁.ae_eq_mk,ae_reflect h₂.ae_eq_mk x,hf] with y hy he h
  rw [ENNReal.ofReal_mul h,add_comm (-y),← sub_eq_add_neg]
  exact congrArg₂ (· * ·) hy he

end HeineShephard.Scaling

