module

public import HeineShephard.Scaling.Approximation
public import HeineShephard.Scaling.Density
public import HeineShephard.Planar.Scalar

/-! # The energy of dilated measures -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter VolumePolynomials
open scoped Topology MeasureTheory

namespace HeineShephard.Scaling
open Interaction Spectral

variable {a b c L : ℝ} {f g : ℝ → ℝ}

def spread (L : ℝ) (f : ℝ → ℝ) := (density f).map (fun x => L * x)

theorem spread_finite (L : ℝ) (hif : Integrable f) : IsFiniteMeasure (spread L f) := by
  let := density_finite hif
  unfold spread
  infer_instance

theorem spread_conv (L : ℝ) (hif : Integrable f) (hig : Integrable g)
    (hf : ∀ᵐ x, 0 ≤ f x) (hg : ∀ᵐ x, 0 ≤ g x) :
    spread L f ∗ spread L g = spread L (conv f g) := by
  have := density_finite hig
  unfold spread
  rw [density_conv hif hig hf hg]
  exact (Measure.map_conv_addMonoidHom (AddMonoidHom.mulLeft L)
    (show Measurable (fun x : ℝ => L * x) by fun_prop)).symm

theorem spread_formula (L : ℝ) (hif : Integrable f) (hf : ∀ᵐ x, 0 ≤ f x) :
    scalar (spread L f) = ∫ x, f x * ∫ y, f y * Real.exp (-|L*x - L*y| / 2) := by
  have := spread_finite L hif
  have h := integral_potential (spread L f) (spread L f)
  unfold spread at h
  rw [scalar,pairing,spread,integral_map (by fun_prop) h.aestronglyMeasurable,
    density_integral hif hf]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [integral_map (by fun_prop) (continuous_cornerKernel (L*x)).aestronglyMeasurable,
    density_integral hif hf]
  rfl

theorem spread_limit (hf : Window a b f) (hp : ∀ᵐ x, 0 ≤ f x) :
    Tendsto (fun L => L * scalar (spread L f)) atTop (𝓝 (4 * sqNorm f)) := by
  simp_rw [spread_formula _ hf.integrable hp]
  exact energy_limit hf

theorem spread_unit (hf : UnitProfile a f) :
    Tendsto (fun L => L * scalar (spread L f)) atTop (𝓝 4) := by
  simpa only [show sqNorm f = 1 from hf.2.2.2,mul_one] using spread_limit (unit_mem hf) hf.2.1

theorem spread_pos (hf : UnitProfile a f) : ∀ᶠ L in atTop, 0 < scalar (spread L f) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), (spread_unit hf).eventually
    (lt_mem_nhds (by norm_num : (0:ℝ) < 4))] with L hL h
  exact pos_of_mul_pos_right h hL.le

end HeineShephard.Scaling

