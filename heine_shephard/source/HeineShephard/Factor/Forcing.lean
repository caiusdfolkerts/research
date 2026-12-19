module

public import HeineShephard.Factor.Resolvent

/-!
# Exact size at the constant profile

Here μ = 2 and the normalized kernel on [0,2] is (2 − x)/4.
Its double terminal primitive is (2 − x)³/24. The difference is
nonnegative and has integral 1/3.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral.Factor

open MeasureTheory Set

theorem normalized_zero {x : ℝ} (hx : x ∈ Seg) :
    val (normalized 0) x = (2 - x) / 4 := by
  have hk : val (K 0) x = 1 - x / 2 := by
    rw [val_K _ hx, kernel_triangle, abs_of_nonneg hx.1, max_eq_right]
    linarith [hx.2]
  rw [normalized, energy_zero symbol_laws]
  change (2 : ℝ)⁻¹ * val (K 0) x = _
  rw [hk]
  ring

theorem back_monomial (f : Curve) (n : ℕ) (c : ℝ)
    (hf : ∀ t ∈ Seg, val f t = (2 - t)^n / c) {x : ℝ} (hx : x ∈ Seg) :
    back f x = (2 - x) ^ (n + 1) / (n + 1 : ℝ) / c := by
  have he : back f x = ∫ t : ℝ in x..2, (2-t)^n / c := by
    refine intervalIntegral.integral_congr fun t ht => hf t ?_
    rw [uIcc_of_le hx.2] at ht
    exact ⟨hx.1.trans ht.1, ht.2⟩
  rw [he, intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => t ^ n) 2, integral_pow, sub_self, zero_pow (by omega), sub_zero]

theorem J_normalized_zero {x : ℝ} (hx : x ∈ Seg) :
    val (J (normalized 0)) x = (2 - x)^2 / 8 := by
  rw [val_J _ hx, back_monomial _ 1 4 (fun _ ht => by rw [normalized_zero ht, pow_one]) hx]
  norm_num
  ring

theorem D_normalized_zero {x : ℝ} (hx : x ∈ Seg) :
    val (D (normalized 0)) x = (2 - x)^3 / 24 := by
  rw [D_apply, val_J _ hx, back_monomial _ 2 8 (fun _ ht => J_normalized_zero ht) hx]
  norm_num
  ring

theorem forcing_nonneg {x : ℝ} (hx : x ∈ Seg) : 0 ≤ val (forcing (normalized 0)) x := by
  change 0 ≤ val (normalized 0) x - val (D (normalized 0)) x
  rw [normalized_zero hx, D_normalized_zero hx]
  have hl : 0 ≤ 2 - x := sub_nonneg.mpr hx.2
  have hh : (2 - x)^2 ≤ 2 ^ 2 := pow_le_pow_left₀ hl (sub_le_self _ hx.1) _
  nlinarith [mul_nonneg hl (sub_nonneg.mpr hh)]

theorem forcing_size : lOne (forcing (normalized 0)) = 1 / 3 := by
  have he : lOne (forcing (normalized 0)) = back (normalized 0) 0 - back (D (normalized 0)) 0 := by
    unfold back
    rw [← intervalIntegral.integral_sub ((continuous_val _).intervalIntegrable _ _)
      ((continuous_val _).intervalIntegrable _ _),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    rw [abs_of_nonneg (forcing_nonneg ht)]
    rfl
  have hz : (0 : ℝ) ∈ Seg := ⟨le_rfl, by norm_num⟩
  rw [he, back_monomial _ 1 4 (fun _ ht => by rw [normalized_zero ht, pow_one]) hz,
    back_monomial _ 3 24 (fun _ ht => D_normalized_zero ht) hz]
  norm_num

end HeineShephard.Spectral.Factor
