module

public import HeineShephard.Planar.Box

/-! The exact energy of μ_L and a scalar mass bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Real
variable {L : ℝ}

theorem sh_exp (L : ℝ) : 2 * sinh (L/2) * exp (-L/2) = 1 - exp (-L) := by
  rw [sinh_eq, mul_div_cancel₀ _ two_ne_zero, sub_mul, ← exp_add, ← exp_add,
    show L/2 + -L/2 = 0 by ring,show -(L/2) + -L/2 = -L by ring,exp_zero]

theorem M_eq (hL : 0 < L) : sinh (L/2) * eBox L + exp (-L/2) = M L := by
  rw [M, eBox]
  field_simp [(sh_pos hL).ne']
  have he := sh_exp L
  rw [neg_div] at he
  linarith only [he]

def potential (L x : ℝ) :=
  sinh (L/2) * (∫ y, cornerKernel x y ∂μBox L) + exp (-L/2) * cosh (x/2)

theorem potential_ge (hL : 0 < L) (x : ℝ) : 1 ≤ potential L x := by
  rw [potential,box_potential hL]
  split
  · exact le_rfl
  · exact one_le_cosh _

theorem potential_ae (hL : 0 < L) : potential L =ᵐ[μBox L] fun _ => 1 := by
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (-L) L) measurableSet_Icc] with x hx
  rw [potential,box_potential hL,ite_eq_left (abs_le.mpr hx)]

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

theorem potential_int (L : ℝ) (hx : Integrable xVal μ) (hy : Integrable yVal μ) :
    Integrable (potential L) μ := by
  unfold potential
  simp_rw [cosh_half]
  exact ((integral_potential μ (μBox L)).const_mul _).add
    (((hx.add hy).div_const _).const_mul _)

theorem integral_potential_eq (L : ℝ) (hx : Integrable xVal μ) (hy : Integrable yVal μ) :
    (∫ x, potential L x ∂μ) =
      sinh (L/2) * pairing μ (μBox L) + exp (-L/2) * ((xMass μ + yMass μ) / 2) := by
  simp only [potential,cosh_half]
  erw [integral_add ((integral_potential μ (μBox L)).const_mul _)
    (((hx.add hy).div_const _).const_mul _),integral_const_mul,integral_const_mul]
  simp only [Pi.add_apply,integral_div,integral_add hx hy]
  rfl

theorem box_scalar (hL : 0 < L) : scalar (μBox L) = eBox L := by
  obtain ⟨hx,hy,_⟩ := μBox_allowed hL
  have he := integral_congr_ae (potential_ae hL)
  rw [integral_potential_eq _ _ hx hy, μBox_x hL, μBox_y hL, integral_const, smul_eq_mul,
    mul_one, μBox_mass hL,← M_eq hL] at he
  exact mul_left_cancel₀ (sh_pos hL).ne' (by unfold scalar; linarith only [he])

theorem box_norm (hL : 0 < L) : ‖cornerMean (μBox L)‖ ^ 2 = eBox L :=
  (scalar_eq _).symm.trans (box_scalar hL)

theorem interval_scalar (hL : 0 < L) : scalar (interval L) = 8 * (L - 1 + exp (-L)) := by
  have he := box_scalar hL
  rw [μBox,scalar_scale _ (factor_pos hL).le,factor,eBox] at he
  field_simp [(sh_pos hL).ne'] at he
  linarith

theorem scalar_mass (hL : 0 < L) (hx : Integrable xVal μ) (hy : Integrable yVal μ) :
    μ.real univ ≤ sinh (L/2) * (‖cornerMean μ‖ * ‖cornerMean (μBox L)‖) +
      exp (-L/2) * ((xMass μ + yMass μ) / 2) := by
  have he := integral_mono (integrable_const 1) (potential_int μ L hx hy) (potential_ge hL)
  rw [integral_potential_eq _ _ hx hy, integral_const, smul_eq_mul,mul_one] at he
  exact he.trans (add_le_add_left (mul_le_mul_of_nonneg_left (pairing_bound _ _)
    (sh_pos hL).le) _)

theorem mass_extremal (hL : 0 < L) (ha : Allowed μ) (h : scalar μ ≤ eBox L) :
    μ.real univ ≤ M L := by
  rw [scalar_eq,← box_norm hL] at h
  have hn := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  rw [← M_eq hL,← box_norm hL,pow_two]
  exact (scalar_mass μ hL ha.1 ha.2.1).trans (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) (sh_pos hL).le)
    (mul_le_of_le_one_right (exp_pos _).le (by linarith [ha.2.2.1,ha.2.2.2])))

end HeineShephard.Interaction
