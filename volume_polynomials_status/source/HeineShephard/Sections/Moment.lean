module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.Prod
public import HeineShephard.Sections.Curve

/-! # The slope distribution and its first absolute difference -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace HeineShephard.Sections

/-- Push the horizontal height coordinate forward by the ordinary
derivative. For H = 1 this is a probability law. -/
def slopes (H : ℝ) (f : ℝ → ℝ) := (volume.restrict (Icc 0 H)).map (deriv f)

def E (μ : Measure ℝ) := ∫ z : ℝ × ℝ, |z.1-z.2| ∂μ.prod μ

variable {H : ℝ} {f : ℝ → ℝ}

instance slopes_finite (H : ℝ) (f : ℝ → ℝ) : IsFiniteMeasure (slopes H f) := by
  unfold slopes
  infer_instance

theorem slopes_mass (H : ℝ) (f : ℝ → ℝ) : slopes H f univ = ENNReal.ofReal H := by
  rw [slopes,Measure.map_apply (measurable_deriv _) MeasurableSet.univ]
  simp [Real.volume_Icc]

instance slopes_probability (f : ℝ → ℝ) : IsProbabilityMeasure (slopes 1 f) :=
  ⟨by simp [slopes_mass]⟩

theorem Curve.first_moment (h : Curve H f) : Integrable (fun x => x) (slopes H f) :=
  (integrable_map_measure (by fun_prop) (measurable_deriv f).aemeasurable).mpr h.integrableOn

theorem slopes_E (h : Curve H f) :
    E (slopes H f) =
    ∫ x in (0:ℝ)..H, ∫ y in (0:ℝ)..H, |deriv f x - deriv f y| := by
  let μ := volume.restrict (Icc 0 H)
  have hi : Integrable (deriv f) μ := h.integrableOn
  have hp : Integrable (fun z => |deriv f z.1 - deriv f z.2|) (μ.prod μ) :=
    ((hi.comp_fst μ).sub (hi.comp_snd μ)).abs
  rw [E,slopes,Measure.map_prod_map _ _ (measurable_deriv _) (measurable_deriv _)]
  rw [integral_map ((measurable_deriv f).prodMap (measurable_deriv f)).aemeasurable
    (by fun_prop)]
  change (∫ z, |deriv f z.1 - deriv f z.2| ∂μ.prod μ) = _
  rw [integral_prod _ hp]
  simp only [μ,intervalIntegral.integral_of_le h.pos.le,integral_Icc_eq_integral_Ioc]

theorem Curve.inner (h : Curve H f) {x : ℝ} (hx : x ∈ Icc 0 H) (hd : DifferentiableAt ℝ f x) :
    (∫ y in (0:ℝ)..H, |deriv f x - deriv f y|) =
      2 * (deriv f x * x) - H * deriv f x + (f 0 + f H) - 2 * f x := by
  have hs : IntervalIntegrable (deriv f) volume 0 x :=
    h.integrable.mono_set (by rw [uIcc_of_le hx.1,uIcc_of_le h.pos.le]; exact Icc_subset_Icc le_rfl hx.2)
  have ht : IntervalIntegrable (deriv f) volume x H :=
    h.integrable.mono_set (by rw [uIcc_of_le hx.2,uIcc_of_le h.pos.le]; exact Icc_subset_Icc hx.1 le_rfl)
  have hs' : IntervalIntegrable (fun y => deriv f x - deriv f y) volume 0 x :=
    intervalIntegrable_const.sub hs
  have ht' : IntervalIntegrable (fun y => deriv f x - deriv f y) volume x H :=
    intervalIntegrable_const.sub ht
  have hleft : (∫ y in (0:ℝ)..x, |deriv f x - deriv f y|) =
      ∫ y in (0:ℝ)..x, deriv f x - deriv f y := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hx.1]
    filter_upwards [h.ae_mem] with y hey hy
    have hy' : y ∈ Icc 0 H := ⟨hy.1.le,hy.2.trans hx.2⟩
    exact abs_of_nonneg (sub_nonneg.mpr (h.monotone hy' hx (hey hy') hd hy.2))
  have hright : (∫ y in x..H, |deriv f x - deriv f y|) =
      ∫ y in x..H, deriv f y - deriv f x := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hx.2]
    filter_upwards [h.ae_mem] with y hey hy
    have hy' : y ∈ Icc 0 H := ⟨hx.1.trans hy.1.le,hy.2⟩
    rw [abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.mpr (h.monotone hx hy' hd (hey hy') hy.1.le))
  rw [← intervalIntegral.integral_add_adjacent_intervals hs'.abs ht'.abs,
    hleft,hright,intervalIntegral.integral_sub intervalIntegrable_const hs,
    intervalIntegral.integral_sub ht intervalIntegrable_const,intervalIntegral.integral_const,
    intervalIntegral.integral_const,h.delta le_rfl hx.2 hx.1,h.delta hx.1 le_rfl hx.2]
  simp only [smul_eq_mul]
  ring

/-- The double integral of slope differences measures the deficit
from the chord joining the two endpoint values. -/
theorem Curve.distance_formula (h : Curve H f) :
    E (slopes H f) = 2 * H * (f 0 + f H) - 4 * ∫ t in (0:ℝ)..H, f t := by
  rw [slopes_E h]
  have hf : IntervalIntegrable f volume 0 H := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h.pos.le]
    exact h.cont
  have hi : IntervalIntegrable (fun x => deriv f x * x) volume 0 H :=
    h.integrable.mul_continuousOn continuousOn_id
  have hs := (hi.const_mul 2).sub (h.integrable.const_mul H)
  have hc : IntervalIntegrable (fun _ => f 0 + f H) volume 0 H := intervalIntegrable_const
  calc
    _ = ∫ x in (0:ℝ)..H, 2 * (deriv f x * x) - H * deriv f x + (f 0 + f H) - 2 * f x := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le h.pos.le]
      filter_upwards [h.ae_mem] with x hd hx
      have hx' := Ioc_subset_Icc_self hx
      exact h.inner hx' (hd hx')
    _ = _ := by
      rw [intervalIntegral.integral_sub (hs.add hc) (hf.const_mul 2),
        intervalIntegral.integral_add hs hc,intervalIntegral.integral_sub (hi.const_mul 2)
          (h.integrable.const_mul H),intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,h.moment,h.delta le_rfl le_rfl h.pos.le]
      simp only [smul_eq_mul]
      ring

end HeineShephard.Sections
