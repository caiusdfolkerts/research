module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import HeineShephard.Sections.Moment

/-! # Characterizing slope laws by supporting lines -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace HeineShephard.Sections

variable {μ ν : Measure ℝ} {f g : ℝ → ℝ}

/-- The open and closed cumulative masses bound every secant slope.
This formulation keeps atoms without any one-sided choices. -/
def Tracks (μ : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃s t : ℝ⦄, s < t →
    μ.real (Iio s) * (t-s) ≤ f t - f s ∧ f t - f s ≤ μ.real (Iic t) * (t-s)

theorem Tracks.add [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : Tracks μ f) (k : Tracks ν g) :
    Tracks (μ + ν) (fun s => f s + g s) := by
  intro s t hst
  rw [measureReal_add_apply (measure_ne_top μ _) (measure_ne_top ν _),
    measureReal_add_apply (measure_ne_top μ _) (measure_ne_top ν _),add_mul,add_mul]
  constructor <;> linarith [(h hst).1,(h hst).2,(k hst).1,(k hst).2]

theorem Tracks.congr (h : Tracks μ f) (he : ∀ s t, g t - g s = f t - f s) : Tracks μ g := by
  intro s t hst
  rw [he]
  exact h hst

def shift (μ : Measure ℝ) (r : ℝ) := μ.map (fun x => x+r)

instance shift_finite [IsFiniteMeasure μ] (r : ℝ) : IsFiniteMeasure (shift μ r) :=
  Measure.isFiniteMeasure_map _ _

theorem Tracks.shifted (h : Tracks μ f) (r : ℝ) : Tracks (shift μ r) (fun s => f (s-r)) := by
  intro s t hst
  have h₁ : (fun x => x+r) ⁻¹' Iio s = Iio (s-r) := by
    ext x
    exact lt_sub_iff_add_lt.symm
  have h₂ : (fun x => x+r) ⁻¹' Iic t = Iic (t-r) := by
    ext x
    exact le_sub_iff_add_le.symm
  rw [measureReal_def,measureReal_def,shift,Measure.map_apply (by fun_prop) measurableSet_Iio,
    Measure.map_apply (by fun_prop) measurableSet_Iic,h₁,h₂]
  have ha := h (sub_lt_sub_right hst r)
  rwa [sub_sub_sub_cancel_right] at ha

theorem cumulative_limit (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℝ) :
    Tendsto (fun t => μ.real (Iic t)) (𝓝[>] s) (𝓝 (μ.real (Iic s))) := by
  have hi : IntegrableOn (fun _ => (1:ℝ)) (Ioi s) μ := integrable_const _
  have hj : ContinuousWithinAt (fun t => μ.real (Ioi t)) (Ici s) s := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using hi.continuousWithinAt_Ici_primitive_Ioi
  have he : (fun t => μ.real (Iic t)) = fun t => μ.real univ - μ.real (Ioi t) := by
    funext t
    have hh := measureReal_add_measureReal_compl (μ := μ) (measurableSet_Iic (a := t))
    rw [compl_Iic] at hh
    exact eq_sub_iff_add_eq.mpr hh
  change ContinuousWithinAt (fun t => μ.real (Iic t)) (Ioi s) s
  rw [he]
  exact continuousWithinAt_const.sub (hj.mono Ioi_subset_Ici_self)

theorem Tracks.cumulative_le [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Tracks μ f) (k : Tracks ν f) (s : ℝ) : μ.real (Iic s) ≤ ν.real (Iic s) := by
  apply ge_of_tendsto (cumulative_limit ν s)
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨u,hu,hu'⟩ := exists_between (show s < t from ht)
  refine (measureReal_mono (Iic_subset_Iio.mpr hu)).trans ?_
  exact le_of_mul_le_mul_right ((h hu').1.trans (k hu').2) (sub_pos.mpr hu')

theorem Tracks.unique [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Tracks μ f) (k : Tracks ν f) : μ = ν := by
  apply Measure.ext_of_Iic
  intro s
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    ((h.cumulative_le k s).antisymm (k.cumulative_le h s))

variable {H : ℝ}

/-- A maximizer of sx−f(x) splits the distribution at slope s. -/
theorem Curve.split (h : Curve H f) {s x : ℝ} (hx : x ∈ Icc 0 H)
    (he : ∀ y ∈ Icc 0 H, s*y - f y ≤ s*x - f x) :
    (slopes H f).real (Iio s) ≤ x ∧ x ≤ (slopes H f).real (Iic s) := by
  let μ := volume.restrict (Icc 0 H)
  have hi : μ.real (Icc 0 x) = x := by
    rw [measureReal_restrict_apply measurableSet_Icc,
      inter_eq_self_of_subset_left (Icc_subset_Icc le_rfl hx.2),measureReal_def,
      Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hx.1]
  have hj : μ.real (Ico 0 x) = x := by
    rw [measureReal_restrict_apply measurableSet_Ico,
      inter_eq_self_of_subset_left (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hx.2)),
      measureReal_def,Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal hx.1]
  constructor
  · refine le_trans ?_ hi.le
    rw [measureReal_def,slopes,Measure.map_apply (measurable_deriv _) measurableSet_Iio]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [h.ae_diff,ae_restrict_mem measurableSet_Icc] with y hd hy
    intro hy'
    have ht : deriv f y < s := hy'
    refine ⟨hy.1,le_of_not_gt fun hxy => ?_⟩
    have hs := h.convex.slope_le_deriv hx hy hxy hd
    rw [slope_def_field] at hs
    have hh := (div_lt_iff₀ (sub_pos.mpr hxy)).mp (hs.trans_lt ht)
    linarith [he y hy]
  · refine le_trans hj.ge ?_
    rw [measureReal_def (slopes H f),slopes,Measure.map_apply (measurable_deriv _) measurableSet_Iic]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [h.ae_diff,ae_restrict_mem measurableSet_Icc] with y hd hy
    intro hy'
    have hyx : y < x := hy'.2
    change deriv f y ≤ s
    refine (h.convex.deriv_le_slope hy hx hyx hd).trans ?_
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hyx)]
    linarith [he y hy]

theorem Curve.tracks (h : Curve H f)
    (he : ∀ s, ∃ x ∈ Icc 0 H, g s = s*x - f x ∧ ∀ y ∈ Icc 0 H, s*y - f y ≤ g s) :
    Tracks (slopes H f) g := by
  intro s t hst
  obtain ⟨x,hx,hx',hs⟩ := he s
  obtain ⟨y,hy,hy',ht⟩ := he t
  have h₁ := (h.split (s := s) hx (fun z hz => (hs z hz).trans_eq hx')).1
  have h₂ := (h.split (s := t) hy (fun z hz => (ht z hz).trans_eq hy')).2
  constructor
  · refine (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hst.le)).trans ?_
    linarith [ht x hx]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hst.le))
    linarith [hs y hy]

end HeineShephard.Sections
