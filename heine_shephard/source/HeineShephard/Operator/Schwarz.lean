module

public import HeineShephard.Operator.Sequences
public import HeineShephard.Scaling.Intervals
public import PaperLib.MeasureTheory.Function.RieszRearrangement1D

/-!
# Schwarz rearrangement of an admissible profile

We use the one-dimensional Riesz theorem of Google DeepMind's PaperLib
and the Schwarz rearrangement API of Tau Ceti. All changes between the
extended-valued rearrangement and the real-valued L² profile are made
almost everywhere. This avoids any bound on the essential supremum.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TauCeti
open scoped Topology RealInnerProductSpace ENNReal

namespace HeineShephard.Spectral.Schwarz

variable {a : ℝ} {f : ℝ → ℝ}

def nn (f : ℝ → ℝ) (x : ℝ) := ENNReal.ofReal (f x)

def rearrange (f : ℝ → ℝ) (x : ℝ) :=
  (schwarzRearrangement volume (nn f) x).toReal

theorem measurable (f : ℝ → ℝ) : Measurable (rearrange f) :=
  (measurable_schwarzRearrangement volume (nn f)).ennreal_toReal

theorem nn_rearrange (hf : Window (-a) a f) :
    nn (rearrange f) =ᵐ[volume] schwarzRearrangement volume (nn f) := by
  filter_upwards [hf.integrable.ae_schwarzRearrangement_ofReal_ne_top] with x hx
  exact ENNReal.ofReal_toReal hx

theorem unimodal (hf : Window (-a) a f) : AeUnimodal 0 (rearrange f) := by
  refine ⟨Eventually.of_forall fun _ => ENNReal.toReal_nonneg, fun t => ?_⟩
  filter_upwards [hf.integrable.ae_schwarzRearrangement_ofReal_ne_top] with x hx h
  apply ENNReal.toReal_mono hx
  apply schwarzRearrangement_le_of_norm_le
  simpa only [Real.norm_eq_abs,sub_zero,sq_le_sq] using h

theorem outside (hf : Window (-a) a f) {x : ℝ} (hx : x ∉ Icc (-a) a) :
    rearrange f x = 0 := by
  have hm : volume {y | 0 < nn f y} ≤ volume (Icc (-a) a) := by
    apply measure_mono_ae
    filter_upwards [hf.supp] with y hy h
    by_contra hn
    change 0 < ENNReal.ofReal (f y) at h
    simp [hy hn] at h
  have hv : volume (Icc (-a) a) ≤ volume (Metric.ball (0 : ℝ) ‖x‖) := by
    rw [Real.volume_Icc,Real.volume_ball,Real.norm_eq_abs]
    apply ENNReal.ofReal_le_ofReal
    have h : a < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
    linarith
  have he : schwarzRearrangement volume (nn f) x = 0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt (fun h =>
      (not_lt_of_ge (hm.trans hv)) ((lt_schwarzRearrangement_iff volume).mp h)))
  simp [rearrange,he]

theorem mass (hf : Window (-a) a f) (hn : ∀ᵐ x, 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal ((rearrange f x)^2)) = ENNReal.ofReal (sqNorm f) := by
  have h := lintegral_rpow_schwarzRearrangement volume
    hf.mem.aemeasurable.ennreal_ofReal (p := 2) (by norm_num)
  simp only [ENNReal.rpow_ofNat] at h
  rw [sqNorm,ofReal_integral_eq_lintegral_ofReal hf.mem.integrable_sq
    (Eventually.of_forall fun x => sq_nonneg (f x))]
  refine Eq.trans ?_ (h.trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [(unimodal hf).nonneg,nn_rearrange hf] with x hx he
    exact (ENNReal.ofReal_pow hx 2).trans (congrArg (· ^ 2) he)
  · apply lintegral_congr_ae
    filter_upwards [hn] with x hx
    exact (ENNReal.ofReal_pow hx 2).symm

theorem window (hf : Window (-a) a f) (hn : ∀ᵐ x, 0 ≤ f x) :
    Window (-a) a (rearrange f) := by
  refine ⟨(memLp_two_iff_integrable_sq (measurable f).aestronglyMeasurable).mpr ?_,
    Eventually.of_forall fun _ => outside hf⟩
  refine ⟨((measurable f).pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg (rearrange f x))).mpr ?_⟩
  rw [mass hf hn]
  exact ENNReal.ofReal_lt_top

theorem norm (hf : Window (-a) a f) (hn : ∀ᵐ x, 0 ≤ f x) :
    sqNorm (rearrange f) = sqNorm f := by
  have h := (window hf hn).mem.integrable_sq
  rw [sqNorm,integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => sq_nonneg (rearrange f x)) h.aestronglyMeasurable,
    mass hf hn,ENNReal.toReal_ofReal (sqNorm_nonneg _)]

theorem unit (hf : UnitProfile a f) : UnitProfile a (rearrange f) :=
  let w := window (unit_mem hf) hf.2.1
  ⟨w.mem,(unimodal (unit_mem hf)).nonneg,w.supp,(norm (unit_mem hf) hf.2.1).trans hf.2.2.2⟩

end HeineShephard.Spectral.Schwarz
