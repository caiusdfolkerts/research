module

public import HeineShephard.Planar.BoxEnergy

/-! A weighted estimate for a translated scalar measure, including zero weights. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Real

theorem xVal_add (x y : ℝ) : xVal (x+y) = xVal x * xVal y := by
  simp only [xVal,mul_add,exp_add]

theorem yVal_add (x y : ℝ) : yVal (x+y) = yVal x * yVal y := by
  simp only [yVal,mul_add,exp_add]

variable (μ : Measure ℝ) (d : ℝ)

theorem shift_x (hx : Integrable xVal μ) : Integrable xVal (μ.map (· + d)) := by
  exact (integrable_map_measure (by unfold xVal; fun_prop) (by fun_prop)).mpr
    (by simpa only [Function.comp_def,xVal_add] using hx.mul_const (xVal d))

theorem shift_y (hy : Integrable yVal μ) : Integrable yVal (μ.map (· + d)) := by
  exact (integrable_map_measure (by unfold yVal; fun_prop) (by fun_prop)).mpr
    (by simpa only [Function.comp_def,yVal_add] using hy.mul_const (yVal d))

theorem shift_xMass : xMass (μ.map (· + d)) = xMass μ * xVal d := by
  rw [xMass,integral_map (by fun_prop) (by unfold xVal; fun_prop)]
  simp only [xVal_add,integral_mul_const,xMass]

theorem shift_yMass : yMass (μ.map (· + d)) = yMass μ * yVal d := by
  rw [yMass,integral_map (by fun_prop) (by unfold yVal; fun_prop)]
  simp only [yVal_add,integral_mul_const,yMass]

variable [IsFiniteMeasure μ]
theorem shift_norm : ‖cornerMean (μ.map (· + d))‖ = ‖cornerMean μ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← scalar_eq,← scalar_eq,scalar_spectral,scalar_spectral]
  simp only [charFun_map_add_const,Complex.normSq_eq_norm_sq, norm_mul,
    Complex.norm_exp,Complex.mul_re,Complex.I_re, Complex.I_im,Complex.ofReal_im,
    mul_zero, sub_zero,Real.exp_zero,mul_one]

theorem scalar_weighted {L : ℝ} (hL : 0 < L) (hx : Integrable xVal μ)
    (hy : Integrable yVal μ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    2 * (p*q*μ.real univ) ≤
      2*sinh (L/2)*‖cornerMean (μBox L)‖*(p*q*‖cornerMean μ‖) +
      exp (-L/2) * (p^2*xMass μ + q^2*yMass μ) := by
  have he : 0 ≤ exp (-L/2) * (p^2*xMass μ + q^2*yMass μ) :=
    mul_nonneg (exp_pos _).le (add_nonneg (mul_nonneg (sq_nonneg _) (xMass_nonneg _))
      (mul_nonneg (sq_nonneg _) (yMass_nonneg _)))
  rcases hp.eq_or_lt with hp|hp
  · simpa only [← hp,zero_mul,mul_zero,zero_add] using he
  rcases hq.eq_or_lt with hq|hq
  · simpa only [← hq,zero_mul,mul_zero,zero_add] using he
  let s := 2 * log (q/p)
  have hx' : xVal s = p/q := by
    rw [xVal,show (-1/2:ℝ)*s = -log (q/p) by unfold s; ring,exp_neg,
      exp_log (div_pos hq hp),inv_div]
  have hy' : yVal s = q/p := by
    rw [yVal,show (1/2:ℝ)*s = log (q/p) by unfold s; ring,exp_log (div_pos hq hp)]
  have h := scalar_mass (μ.map (· + s)) hL (shift_x μ s hx) (shift_y μ s hy)
  rw [shift_xMass,shift_yMass,shift_norm,hx',hy',measureReal_def,
    Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,← measureReal_def] at h
  rw [← mul_assoc 2 (p*q)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*(p*q))).trans_eq ?_
  field_simp

end HeineShephard.Interaction
