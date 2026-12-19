module

public import HeineShephard.Scaling.Spread
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Matching the two prescribed energies exactly -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology MeasureTheory ENNReal

namespace HeineShephard.Scaling
open Interaction Spectral

variable {a c L : ℝ} {f : ℝ → ℝ}

def weight (a L : ℝ) (f : ℝ → ℝ) :=
  Real.sqrt (Real.exp (-a*L) / scalar (spread L f))

def fit (a L : ℝ) (f : ℝ → ℝ) := scale (weight a L f) (spread L f)

theorem weight_nonneg (a L : ℝ) (f : ℝ → ℝ) : 0 ≤ weight a L f := Real.sqrt_nonneg _

theorem weight_sq (a L : ℝ) (f : ℝ → ℝ) :
    weight a L f ^ 2 = Real.exp (-a*L) / scalar (spread L f) :=
  Real.sq_sqrt (div_nonneg (Real.exp_pos _).le (scalar_nonneg _))

theorem fit_scalar (a : ℝ) (hp : 0 < scalar (spread L f)) :
    scalar (fit a L f) = Real.exp (-a*L) := by
  rw [fit,scalar_scale _ (weight_nonneg _ _ _),weight_sq,div_mul_cancel₀ _ hp.ne']

theorem fit_finite (a L : ℝ) (hf : UnitProfile c f) : IsFiniteMeasure (fit a L f) := by
  have := spread_finite L (unit_mem hf).integrable
  unfold fit
  infer_instance

theorem fit_mass (a L : ℝ) (f : ℝ → ℝ) :
    (fit a L f).real univ = weight a L f * (density f).real univ := by
  rw [fit,mass_scale _ (weight_nonneg _ _ _),spread,measureReal_def,
    Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ]
  rfl

theorem fit_support (a : ℝ) (hf : UnitProfile c f) (hL : 0 < L) :
    ∀ᵐ x ∂fit a L f, x ∈ Icc (-(c*L)) (c*L) := by
  unfold fit scale
  refine Measure.ae_smul_measure ?_ _
  rw [spread,ae_map_iff (p := fun x => x ∈ Icc (-(c*L)) (c*L)) (by fun_prop) measurableSet_Icc,density,
    ae_withDensity_iff' hf.1.aemeasurable.ennreal_ofReal]
  filter_upwards [hf.2.2.1] with x hx h
  have ht : x ∈ Icc (-c) c := by
    by_contra hn
    exact h (by simp [hx hn])
  exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

theorem fit_mass_bound (hf : UnitProfile c f) (hc : c < a) :
    ∀ᶠ L in atTop, (fit a L f).real univ * Real.exp (c*L/2) ≤ 1 := by
  have hd : Tendsto (fun L : ℝ => L * Real.exp (-(a-c) * L)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (a-c) (sub_pos.mpr hc)
  have hm := hd.mul_const ((density f).real univ ^ 2)
  rw [zero_mul] at hm
  filter_upwards [hm.eventually_lt (spread_unit hf) (by norm_num), spread_pos hf,
    eventually_gt_atTop (0 : ℝ)] with L hl hp hL
  rw [fit_mass]
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,mul_pow,weight_sq, ← Real.exp_nat_mul, one_pow]
  simp only [Nat.cast_ofNat]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hp,one_mul]
  apply (mul_le_mul_iff_right₀ hL).mp
  have he : Real.exp (-(a-c)*L) = Real.exp (-a*L) * Real.exp (2 * (c*L/2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at hl
  linarith

end HeineShephard.Scaling

