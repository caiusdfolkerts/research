module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp

/-!
# Late zeros and limiting differences

The analytic error need only tend to zero. No estimate for its derivative
is used. In particular no assertion that there is exactly one zero in each
late period enters the argument.
-/

@[expose] public section
noncomputable section

namespace HeineShephard
open Filter Set Real
open scoped Topology

/-- The set D from the proof of Proposition 5.7. -/
def LateDifferences (Z : Set ℝ) : Set ℝ :=
  {u | ∀ ε : ℝ, 0 < ε → ∀ T : ℝ, 0 < T →
    ∃ x y : ℝ, x ∈ Z ∧ y ∈ Z ∧ T < x ∧ T < y ∧ |y - x - u| < ε}

namespace Oscillation

variable {ω θ : ℝ} {f : ℝ → ℝ} {Z : Set ℝ}

theorem small_sine_at_zeros
    (ha : Tendsto (fun x => f x - sin (ω * x + θ)) atTop (𝓝 0))
    (hz : ∀ᶠ x in atTop, x ∈ Z ↔ f x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, x ∈ Z → |sin (ω * x + θ)| < ε := by
  filter_upwards [hz, (Metric.tendsto_nhds.mp ha) ε hε] with x hx he h
  simpa only [dist_zero_right, Real.norm_eq_abs, hx.mp h, zero_sub, abs_neg] using he

theorem sine_of_difference (a b : ℝ) :
    |sin (a - b)| ≤ |sin a| + |sin b| := by
  rw [sin_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add
    (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
    (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

theorem limit_difference_sine (hω : 0 < ω)
    (ha : Tendsto (fun x => f x - sin (ω * x + θ)) atTop (𝓝 0))
    (hz : ∀ᶠ x in atTop, x ∈ Z ↔ f x = 0)
    {u : ℝ} (hu : u ∈ LateDifferences Z) : sin (ω * u) = 0 := by
  by_contra hn
  let δ := |sin (ω * u)| / 4
  have hδ : 0 < δ := div_pos (abs_pos.mpr hn) (by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (small_sine_at_zeros ha hz hδ)
  obtain ⟨x, y, hx, hy, htx, hty, hxy⟩ :=
    hu (δ / ω) (div_pos hδ hω) (max T 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hs := (sine_of_difference (ω * y + θ) (ω * x + θ)).trans_lt
    (add_lt_add (hT y ((le_max_left _ _).trans hty.le) hy)
      (hT x ((le_max_left _ _).trans htx.le) hx))
  rw [show ω * y + θ - (ω * x + θ) = ω * (y - x) by ring] at hs
  have he := abs_sin_sub_sin_le (ω * (y - x)) (ω * u)
  rw [← mul_sub, abs_mul, abs_of_pos hω] at he
  have he' := he.trans_lt ((lt_div_iff₀' hω).mp hxy)
  have htri := abs_sub (sin (ω * (y - x))) (sin (ω * (y - x)) - sin (ω * u))
  rw [sub_sub_cancel] at htri
  dsimp [δ] at *
  linarith

/-- Each late zero of the unperturbed sinusoid has a true zero nearby.
The threshold is uniform over the lattice. -/
theorem zero_near (hω : 0 < ω)
    (ha : Tendsto (fun x => f x - sin (ω * x + θ)) atTop (𝓝 0))
    (hc : ∀ᶠ x in atTop, ContinuousAt f x)
    (hz : ∀ᶠ x in atTop, x ∈ Z ↔ f x = 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : ω * δ < π) :
    ∀ᶠ z in atTop, sin (ω * z + θ) = 0 → ∃ x ∈ Z, |x - z| ≤ δ := by
  have hp := sin_pos_of_pos_of_lt_pi (mul_pos hω hδ) hδ'
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((hc.and hz).and (Metric.tendsto_nhds.mp ha _ hp))
  filter_upwards [eventually_ge_atTop (T + δ)] with z htz hs
  have hL : T ≤ z - δ := by linarith
  have hR : T ≤ z + δ := by linarith
  have hct : ContinuousOn f (Icc (z - δ) (z + δ)) :=
    fun x hx => (hT x (hL.trans hx.1)).1.1.continuousWithinAt
  have hl := (hT _ hL).2
  have hr := (hT _ hR).2
  simp only [dist_zero_right, Real.norm_eq_abs, abs_lt] at hl hr
  rw [show ω * (z - δ) + θ = ω * z + θ - ω * δ by ring, sin_sub, hs] at hl
  rw [show ω * (z + δ) + θ = ω * z + θ + ω * δ by ring, sin_add, hs] at hr
  have hab : z - δ ≤ z + δ := by linarith
  have he : (0 : ℝ) ∈ f '' Icc (z - δ) (z + δ) := by
    rcases sin_eq_zero_iff_cos_eq.mp hs with h | h
    · rw [h] at hl hr
      exact intermediate_value_Icc hab hct ⟨by linarith, by linarith⟩
    · rw [h] at hl hr
      exact intermediate_value_Icc' hab hct ⟨by linarith, by linarith⟩
  obtain ⟨x, hx, hfx⟩ := he
  refine ⟨x, (hT x (hL.trans hx.1)).1.2.mpr hfx, abs_le.mpr ?_⟩
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem arbitrarily_late (hω : 0 < ω) (θ T : ℝ) :
    ∃ z : ℝ, T < z ∧ sin (ω * z + θ) = 0 := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((ω * T + θ) / π)
  have h := (div_lt_iff₀ pi_pos).mp hk
  refine ⟨((k : ℝ) * π - θ) / ω, (lt_div_iff₀' hω).mpr (by linarith), ?_⟩
  rw [mul_div_cancel₀ _ hω.ne', sub_add_cancel]
  exact sin_nat_mul_pi k

theorem sine_limit_difference (hω : 0 < ω)
    (ha : Tendsto (fun x => f x - sin (ω * x + θ)) atTop (𝓝 0))
    (hc : ∀ᶠ x in atTop, ContinuousAt f x)
    (hz : ∀ᶠ x in atTop, x ∈ Z ↔ f x = 0)
    {u : ℝ} (hu : sin (ω * u) = 0) : u ∈ LateDifferences Z := by
  intro ε hε T _
  obtain ⟨δ, hδ, hδε⟩ := exists_between
    (lt_min (half_pos hε) (div_pos pi_pos hω))
  obtain ⟨he, hp⟩ := lt_min_iff.mp hδε
  obtain ⟨R, hR⟩ := eventually_atTop.1
    (zero_near hω ha hc hz hδ ((lt_div_iff₀' hω).mp hp))
  obtain ⟨z, htz, hs⟩ := arbitrarily_late hω θ (max R (T + δ) + |u|)
  have hz' : sin (ω * (z + u) + θ) = 0 := by
    rw [show ω * (z + u) + θ = (ω * z + θ) + ω * u by ring, sin_add, hs, hu]
    ring
  have hz₁ : max R (T + δ) < z := by linarith [abs_nonneg u]
  have hz₂ : max R (T + δ) < z + u := by linarith [neg_le_abs u]
  obtain ⟨r₁, t₁⟩ := max_lt_iff.mp hz₁
  obtain ⟨r₂, t₂⟩ := max_lt_iff.mp hz₂
  obtain ⟨x, hx, hdx⟩ := hR _ r₁.le hs
  obtain ⟨y, hy, hdy⟩ := hR _ r₂.le hz'
  rw [abs_le] at hdx hdy
  exact ⟨x, y, hx, hy, by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- The complete difference set is a lattice, with no need to name its
step in the ordered field. -/
theorem lateDifferences_eq (hω : 0 < ω)
    (ha : Tendsto (fun x => f x - sin (ω * x + θ)) atTop (𝓝 0))
    (hc : ∀ᶠ x in atTop, ContinuousAt f x)
    (hz : ∀ᶠ x in atTop, x ∈ Z ↔ f x = 0) :
    LateDifferences Z = Set.range (fun k : ℤ => (π / ω) * k) := by
  ext u
  constructor
  · intro hu
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp (limit_difference_sine hω ha hz hu)
    refine ⟨k, ?_⟩
    field_simp
    linarith
  · rintro ⟨k, rfl⟩
    apply sine_limit_difference hω ha hc hz
    apply sin_eq_zero_iff.mpr
    exact ⟨k, by field_simp⟩

end Oscillation
end HeineShephard
