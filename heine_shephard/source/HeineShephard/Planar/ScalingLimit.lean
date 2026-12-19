module

public import HeineShephard.Planar.ScalingUpper
public import HeineShephard.Scaling.Lower

/-! Proposition 5.3. The scaling limit in the original t variable and its diagonal case. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Real Scaling Spectral

theorem scaling_exp_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun L : ℝ =>
      J (exp (-a*L)) (exp (-b*L)) / (exp (-a*L)*exp (-b*L)*L)) atTop (𝓝 (Λ a b / 4)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [scaling_upper ha hb (half_pos hε),scaling_lower ha hb (half_pos hε)] with L hu hl
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hε,hu,hl]

/-- The exact scaling limit (5.7). -/
theorem scaling_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t : ℝ => J (t^a) (t^b) / (t^(a+b) * log (1/t)))
      (𝓝[>] 0) (𝓝 (Λ a b / 4)) := by
  refine ((scaling_exp_limit ha hb).comp
    (tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have he (x : ℝ) : exp (-x * log t⁻¹) = t^x := by
    rw [log_inv,neg_mul_neg,mul_comm,Real.rpow_def_of_pos ht']
  simp only [Function.comp_apply,he,one_div,Real.rpow_add ht']

theorem diagonal_limit :
    Tendsto (fun t : ℝ => J t t / (t^2 * log (1/t))) (𝓝[>] 0) (𝓝 (Λ 1 1 / 4)) := by
  simpa only [Real.rpow_one,show (1:ℝ)+1 = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    using scaling_limit (a := 1) zero_lt_one (b := 1) zero_lt_one

end HeineShephard.Interaction
