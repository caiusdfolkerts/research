module

public import HeineShephard.Operator.Mass

/-! # The Hessian estimate on any ball of radius C/r in Lemma 5.6 -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

open CurvatureEstimate

variable {L : ℝ} {h : H}

namespace Variation

theorem objective_interval (hL : long L) (hh : small h) :
    0 ≤ objective L h ∧ objective L h ≤ 2 := by
  have hlo := peak_large symbol_laws base_transform hL hh
  have hhi := (peak_bounds symbol_laws base_transform hL hh).2
  refine ⟨div_nonneg (by linarith : 0 ≤ peak L h) (mass_pos h).le,?_⟩
  rw [objective,div_le_iff₀ (by positivity)]
  linarith [hL.gap_pos,sq_nonneg ‖h‖]

theorem offset_bound (hL : long L) (hh : small h) :
    |4 * mass h - 2 * objective L h| ≤ 2 * firstLoss L h + 8 * ‖h‖^2 := by
  have hu := (objective_interval hL hh).2
  rw [abs_of_nonneg (by linarith [mass_ge h] : 0 ≤ 4 * mass h - 2 * objective L h)]
  have he := mass_objective L h
  rw [mass,peak] at he
  rw [mass]
  linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg ‖h‖)]

theorem divide_mass (h : H) (x : ℝ) : |x| ≤ |mass h * x| := by
  rw [abs_mul,abs_of_pos (mass_pos h)]
  exact le_mul_of_one_le_left (abs_nonneg _) (mass_ge h)

theorem objective_derivative_bound (hL : long L) (hh : tiny h) (d : H) :
    |fderiv ℝ (objective L) h d| ≤ (20000 * firstLoss L h + 4 * ‖h‖) * ‖d‖ := by
  obtain ⟨f,hf⟩ := principal_exists symbol_laws base_transform hL hh.small
  obtain ⟨_,_,_,_,hp⟩ := hf.analytic_family hL hh
  have hm := mass_first hp d
  obtain ⟨hlo,hhi⟩ := objective_interval hL hh.small
  have hc : |2 * ⟪h,d⟫ * objective L h| ≤ 2 * (‖h‖ * ‖d‖) * 2 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg hlo]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num))
      hhi hlo (by positivity)
  apply (divide_mass h _).trans
  rw [eq_sub_of_add_eq' hm.symm]
  apply (abs_sub _ _).trans
  linarith [(hf.derivative_estimates hL hh d).1]

theorem objective_second_bound (hL : long L) (hh : tiny h) (d : H) :
    |fderiv ℝ (fderiv ℝ (objective L)) h d d + 4 * ‖d‖^2| ≤
      (2500000000 * firstLoss L h + 24 * ‖h‖^2) * ‖d‖^2 := by
  obtain ⟨f,hf⟩ := principal_exists symbol_laws base_transform hL hh.small
  obtain ⟨_,_,_,_,hp⟩ := hf.analytic_family hL hh
  have hl := (hh.small.first_level hL).1
  have hu : ‖h‖ ≤ 1 := hh.trans (by norm_num)
  have h₁ : |4 * ⟪h,d⟫ * fderiv ℝ (objective L) h d| ≤
      4 * (‖h‖ * ‖d‖) * ((20000 * firstLoss L h + 4 * ‖h‖) * ‖d‖) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num))
      (objective_derivative_bound hL hh d) (abs_nonneg _) (by positivity)
  have h₂ : |(4 * mass h - 2 * objective L h) * ‖d‖^2| ≤
      (2 * firstLoss L h + 8 * ‖h‖^2) * ‖d‖^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg ‖d‖)]
    exact mul_le_mul_of_nonneg_right (offset_bound hL hh.small) (sq_nonneg _)
  have h₃ := (hf.derivative_estimates hL hh d).2
  have he : mass h * (fderiv ℝ (fderiv ℝ (objective L)) h d d + 4 * ‖d‖^2) =
      (fderiv ℝ (fderiv ℝ (peak L)) h d d - 4 * ⟪h,d⟫ * fderiv ℝ (objective L) h d) +
        (4 * mass h - 2 * objective L h) * ‖d‖^2 := by rw [mass_second hp d]; ring
  apply (divide_mass h _).trans
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_sub _ _).trans (add_le_add h₃ h₁)) h₂).trans
  have hn := mul_le_mul_of_nonneg_right hu (mul_nonneg hl.le (sq_nonneg ‖d‖))
  linarith only [hn,mul_nonneg hl.le (sq_nonneg ‖d‖)]

end Variation

theorem tiny.hessian_bound (hh : tiny h) (hL : long L) :
    AnalyticAt ℝ (objective L) h ∧ hessianError (objective L) h ≤
      2500000000 * firstLoss L h + 24 * ‖h‖^2 := by
  obtain ⟨f,hf⟩ := principal_exists symbol_laws base_transform hL hh.small
  obtain ⟨_,_,_,_,hp⟩ := hf.analytic_family hL hh
  have ha := Variation.analytic_objective hp
  have hl := (hh.small.first_level hL).1
  refine ⟨ha,norm_le_of_diagonal (adjusted_symm ha) (by positivity) ?_⟩
  intro d
  rw [adjusted_apply,real_inner_self_eq_norm_sq]
  exact Variation.objective_second_bound hL hh d

/-- The constant C is arbitrary and fixed before taking the limit in r.
The estimate is uniform over the entire closed ball. -/
theorem hessian_on_every_ball (C : ℝ) :
    ∀ᶠ r : ℝ in atTop, ∀ h : H, ‖h‖ ≤ C/r →
      AnalyticAt ℝ (objective (2*r)) h ∧
      hessianError (objective (2*r)) h ≤ (5000000000 + 24 * C^2) / r^2 := by
  filter_upwards [eventually_ge_atTop (100:ℝ),eventually_ge_atTop (20000*C)]
    with r hr hc
  intro h hh
  have hp : 0 < r := by linarith
  have hL : long (2*r) := by unfold long; linarith
  have ht : tiny h := hh.trans (by rw [div_le_iff₀ hp]; linarith)
  obtain ⟨ha,hb⟩ := ht.hessian_bound hL
  refine ⟨ha,hb.trans ?_⟩
  have hu := (first_bounds symbol_laws base_transform hL ht.small).2
  have hs := pow_le_pow_left₀ (norm_nonneg h) hh 2
  rw [div_pow] at hs
  rw [gap,mul_pow] at hu
  have he : 8 * (1 / ((2:ℝ)^2 * r^2)) = 2 / r^2 := by field_simp; norm_num
  rw [he,div_eq_mul_one_div (2:ℝ)] at hu
  rw [add_div,mul_div_assoc (24:ℝ),div_eq_mul_one_div (5000000000:ℝ)]
  linarith

end HeineShephard.Spectral
