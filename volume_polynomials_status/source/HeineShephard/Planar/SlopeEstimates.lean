module

public import HeineShephard.Planar.TangentUnique

/-! Explicit mass and exponential tail estimates from (5.2). -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Real

variable {w h : ℝ} {ρ : Slope}

theorem Admissible.sumMoments (ha : Admissible w h ρ) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    (∑ i, ∑ j, (xMass (ρ i j) + yMass (ρ i j))) ≤ 2 * (w+h) := by
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => yMass (ρ i j))]
  have hx := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha.row_bound hw i)
  have hy := Finset.sum_le_sum (s := Finset.univ) (fun j _ => ha.col_bound hh j)
  simpa only [Fin.sum_univ_two,two_mul,add_add_add_comm] using add_le_add hx hy

theorem Admissible.totalMass (ha : Admissible w h ρ) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    (∑ i, ∑ j, (ρ i j).real univ) ≤ w+h := by
  let := ha.finite
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [Finset.mul_sum]
  refine le_trans ?_ (ha.sumMoments hw hh)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hp (x : ℝ) : (2:ℝ) ≤ xVal x + yVal x := by
    have hxy : xVal x * yVal x = 1 := by
      rw [xVal,yVal,← exp_add,show (-1/2:ℝ)*x + (1/2)*x = 0 by ring,exp_zero]
    apply le_of_mul_le_mul_left _ (show 0 < xVal x from exp_pos _)
    linarith only [hxy,sq_nonneg (xVal x - 1)]
  have hi := integral_mono (integrable_const (μ := ρ i j) (2:ℝ))
    ((ha.xInt i j).add (ha.yInt i j)) hp
  simp only [Pi.add_apply] at hi
  rw [integral_const,smul_eq_mul,mul_comm,integral_add (ha.xInt i j) (ha.yInt i j)] at hi
  exact hi

theorem Admissible.totalTail (ha : Admissible w h ρ) (hw : 0 ≤ w) (hh : 0 ≤ h) (R : ℝ) :
    (∑ i, ∑ j, (ρ i j).real (Icc (-R) R)ᶜ) ≤ 2 * (w+h) * exp (-R/2) := by
  let := ha.finite
  rw [neg_div,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),Finset.sum_mul]
  refine le_trans ?_ (ha.sumMoments hw hh)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have ht : MeasurableSet (Icc (-R) R)ᶜ := measurableSet_Icc.compl
  have hi := (integrable_const (μ := ρ i j) (exp (R/2))).indicator ht
  have hp (x : ℝ) : (Icc (-R) R)ᶜ.indicator (fun _ => exp (R/2)) x ≤ xVal x + yVal x := by
    by_cases h' : x ∈ (Icc (-R) R)ᶜ
    · rw [Set.indicator_of_mem h']
      have h₀ : ¬ (-R ≤ x ∧ x ≤ R) := h'
      rcases not_and_or.mp h₀ with hx | hx
      · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by linarith)) (exp_pos _).le
      · exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by linarith))
    · rw [Set.indicator_of_notMem h']
      exact add_nonneg (exp_pos _).le (exp_pos _).le
  have hh' := integral_mono hi ((ha.xInt i j).add (ha.yInt i j)) hp
  simp only [Pi.add_apply] at hh'
  rw [integral_indicator ht,setIntegral_const,smul_eq_mul,
    integral_add (ha.xInt i j) (ha.yInt i j)] at hh'
  exact hh'

end HeineShephard.Interaction
