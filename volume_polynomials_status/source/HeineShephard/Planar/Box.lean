module

public import HeineShephard.Planar.Scalar

/-! The measure μ_L and its potential, with the constants of Proposition 5.4. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Real

def interval (L : ℝ) : Measure ℝ := volume.restrict (Icc (-L) L)
def factor (L : ℝ) := (4*sinh (L/2))⁻¹
def μBox (L : ℝ) := scale (factor L) (interval L)
def M (L : ℝ) := L / (2*sinh (L/2))
def eBox (L : ℝ) := (L-1+exp (-L)) / (2*sinh (L/2)^2)

instance finite_interval (L : ℝ) : IsFiniteMeasure (interval L) := by
  unfold interval
  exact ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩

instance finite_μBox (L : ℝ) : IsFiniteMeasure (μBox L) := by unfold μBox; infer_instance

variable {L : ℝ}

theorem sh_pos (hL : 0 < L) : 0 < sinh (L/2) := sinh_pos_iff.mpr (half_pos hL)

theorem factor_pos (hL : 0 < L) : 0 < factor L := inv_pos.mpr (by have := sh_pos hL; positivity)

theorem M_pos (hL : 0 < L) : 0 < M L := div_pos hL (by have := sh_pos hL; positivity)

theorem interval_mass (hL : 0 ≤ L) : (interval L).real univ = 2 * L := by
  simp only [interval,measureReal_def,Measure.restrict_apply_univ,Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ L - -L)]
  ring

theorem μBox_mass (hL : 0 < L) : (μBox L).real univ = M L := by
  rw [μBox,mass_scale _ (factor_pos hL).le,interval_mass hL.le,factor,M]
  field_simp [(sh_pos hL).ne']
  ring

theorem interval_x (hL : 0 ≤ L) : xMass (interval L) = 4 * sinh (L/2) := by
  rw [xMass,interval,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
  have hp (t : ℝ) : xVal t = exp ((0-t)/2) := by unfold xVal; congr 1; ring
  simp_rw [hp, integral_exp_sub_half]
  rw [sinh_eq,zero_sub,zero_sub,neg_neg,neg_div]
  ring

theorem interval_y (hL : 0 ≤ L) : yMass (interval L) = 4 * sinh (L/2) := by
  rw [yMass,interval,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
  have hp (t : ℝ) : yVal t = exp ((t-0)/2) := by unfold yVal; congr 1; ring
  simp_rw [hp,integral_exp_half_sub]
  rw [sinh_eq,sub_zero,sub_zero,neg_div]
  ring

theorem μBox_x (hL : 0 < L) : xMass (μBox L) = 1 := by
  rw [μBox,xMass,integral_scale _ (factor_pos hL).le]
  rw [← xMass,interval_x hL.le,factor,inv_mul_cancel₀ (by have := sh_pos hL; positivity)]

theorem μBox_y (hL : 0 < L) : yMass (μBox L) = 1 := by
  rw [μBox,yMass,integral_scale _ (factor_pos hL).le]
  rw [← yMass,interval_y hL.le,factor,inv_mul_cancel₀ (by have := sh_pos hL; positivity)]

theorem μBox_allowed (hL : 0 < L) : Allowed (μBox L) := by
  refine ⟨?_,?_,(μBox_x hL).le,(μBox_y hL).le⟩
  · exact ((show Continuous xVal by unfold xVal; fun_prop).integrableOn_Icc).smul_measure
      ENNReal.ofReal_ne_top
  · exact ((show Continuous yVal by unfold yVal; fun_prop).integrableOn_Icc).smul_measure
      ENNReal.ofReal_ne_top

theorem cosh_half (x : ℝ) : cosh (x/2) = (xVal x + yVal x)/2 := by
  rw [cosh_eq,xVal,yVal,add_comm]
  congr 2 <;> congr 1 <;> ring

theorem interval_potential (hL : 0 ≤ L) (x : ℝ) :
    (1/4:ℝ) * (∫ y, cornerKernel x y ∂interval L) + exp (-L/2) * cosh (x/2) =
      if |x| ≤ L then 1 else cosh ((|x|-L)/2) := by
  rw [interval,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
  split
  next hx =>
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    have he := cornerTestPotential_inside h₁ h₂
    rw [cornerTestPotential,cornerKernel_of_ge h₁,cornerKernel_of_le h₂] at he
    refine Eq.trans ?_ he
    rw [cosh_eq,← mul_div_assoc,mul_add (exp (-L/2)),← exp_add,← exp_add,
      show -L/2+x/2 = (x-L)/2 by ring, show -L/2 + -(x/2) = (-L-x)/2 by ring]
    ring
  next hx =>
    rcases le_total 0 x with hx₀|hx₀
    · rw [abs_of_nonneg hx₀] at hx ⊢
      rw [integral_cornerKernel_left (by linarith : -L ≤ L) (le_of_not_ge hx),
        cosh_eq,cosh_eq,← mul_div_assoc,mul_add,← exp_add,← exp_add,
        show -L/2+x/2 = (x-L)/2 by ring,
        show -L/2 + -(x/2) = (-L-x)/2 by ring,
        show -((x-L)/2) = (L-x)/2 by ring]
      ring
    · rw [abs_of_nonpos hx₀] at hx ⊢
      rw [integral_cornerKernel_right (by linarith : -L ≤ L) (by linarith : x ≤ -L),
        cosh_eq,cosh_eq,← mul_div_assoc,mul_add,← exp_add,← exp_add,
        show -L/2+x/2 = (x-L)/2 by ring,
        show -L/2 + -(x/2) = (-x-L)/2 by ring,
        show -((-x-L)/2) = (x- -L)/2 by ring]
      ring

theorem box_potential (hL : 0 < L) (x : ℝ) :
    sinh (L/2) * (∫ y, cornerKernel x y ∂μBox L) + exp (-L/2) * cosh (x/2) =
      if |x| ≤ L then 1 else cosh ((|x|-L)/2) := by
  rw [μBox,integral_scale _ (factor_pos hL).le,← mul_assoc,
    show sinh (L/2) * factor L = 1/4 by unfold factor; field_simp [(sh_pos hL).ne']]
  exact interval_potential hL.le x

end HeineShephard.Interaction
