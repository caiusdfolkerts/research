module

public import HeineShephard.Scaling.Fit

/-! # admissible measures from profiles supported strictly inside the intervals -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology MeasureTheory

namespace HeineShephard.Scaling
open Spectral Interaction

variable {a b c d L : ℝ} {f g : ℝ → ℝ}

theorem exp_moment {μ : Measure ℝ} [IsFiniteMeasure μ] {r : ℝ}
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (-r) r) (hm : μ.real univ * Real.exp (r / 2) ≤ 1)
    {φ : ℝ → ℝ} (hc : Continuous φ)
    (hp : ∀ x ∈ Icc (-r) r, ‖φ x‖ ≤ Real.exp (r / 2)) :
    Integrable φ μ ∧ (∫ x, φ x ∂μ) ≤ 1 := by
  have h : ∀ᵐ x ∂μ, ‖φ x‖ ≤ Real.exp (r / 2) := hs.mono hp
  have hi := (integrable_const (Real.exp (r / 2)) (μ := μ)).mono' hc.aestronglyMeasurable h
  refine ⟨hi, (integral_mono_ae hi (integrable_const (Real.exp (r/2))) ?_).trans ?_⟩
  · exact h.mono fun x hx => (le_abs_self (φ x)).trans hx
  · rwa [integral_const, smul_eq_mul]

theorem fit_allowed (hf : UnitProfile c f) (hc : c < a) :
    ∀ᶠ L in atTop, Allowed (fit a L f) := by
  filter_upwards [fit_mass_bound hf hc, eventually_gt_atTop (0 : ℝ)] with L hm hL
  have := fit_finite a L hf
  have hs := fit_support a hf hL
  have hx := exp_moment hs hm (φ := xVal) (by unfold xVal; fun_prop) (by
    intro x he
    rw [xVal,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    linarith [he.1])
  have hy := exp_moment hs hm (φ := yVal) (by unfold yVal; fun_prop) (by
    intro x he
    rw [yVal,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    linarith [he.2])
  exact ⟨hx.1,hy.1,hx.2,hy.2⟩

def crossRatio (L : ℝ) (f g : ℝ → ℝ) :=
  (L * scalar (spread L (conv f g))) /
    ((L * scalar (spread L f)) * (L * scalar (spread L g)))

theorem cross_limit (hf : UnitProfile c f) (hg : UnitProfile d g) :
    Tendsto (fun L => crossRatio L f g) atTop (𝓝 (sqNorm (conv f g) / 4)) := by
  have hn := spread_limit ((unit_mem hf).convolve (unit_mem hg))
    (Eventually.of_forall (conv_nonneg hf.2.1 hg.2.1))
  have hd := (spread_unit hf).mul (spread_unit hg)
  have ht := hn.div hd (by norm_num)
  rw [show 4 * sqNorm (conv f g) / (4*4) = sqNorm (conv f g) / 4 by ring] at ht
  exact ht


theorem cross_bound (hf : UnitProfile c f) (hg : UnitProfile d g) (hc : c < a) (hd : d < b) :
    ∀ᶠ L in atTop, crossRatio L f g ≤
      J (Real.exp (-a*L)) (Real.exp (-b*L)) / (Real.exp (-a*L) * Real.exp (-b*L) * L) := by
  filter_upwards [fit_allowed hf hc,fit_allowed hg hd,spread_pos hf,spread_pos hg,
    eventually_gt_atTop (0 : ℝ)] with L hu hv h₁ h₂ hL
  have := fit_finite a L hf
  have := fit_finite b L hg
  have := spread_finite L (unit_mem hg).integrable
  have hm := hu.lower hv
  rw [fit_scalar a h₁, fit_scalar b h₂, fit, fit, conv_scale _ _ (weight_nonneg _ _ _),
    scalar_scale _ (mul_nonneg (weight_nonneg _ _ _) (weight_nonneg _ _ _)),
    mul_pow,weight_sq,weight_sq,
    spread_conv L (unit_mem hf).integrable (unit_mem hg).integrable hf.2.1 hg.2.1] at hm
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hm
  unfold crossRatio
  field_simp

end HeineShephard.Scaling

