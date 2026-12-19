module

public import HeineShephard.Planar.InteractionJ
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Scalar kernels, scaling, and embedding a measure in one matrix entry. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

def scalar (μ : Measure ℝ) := pairing μ μ

theorem scalar_nonneg (μ : Measure ℝ) : 0 ≤ scalar μ := pairing_nonneg _ _

theorem scalar_eq (μ : Measure ℝ) [IsFiniteMeasure μ] : scalar μ = ‖cornerMean μ‖ ^ 2 :=
  pairing_self _

theorem scalar_spectral (μ : Measure ℝ) [IsFiniteMeasure μ] :
    scalar μ = ∫ ξ, Complex.normSq (charFun μ ξ) ∂cornerSpectralMeasure :=
  (scalar_eq μ).trans (corner_spectral_energy μ).symm

theorem pairing_bound (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    pairing μ ν ≤ ‖cornerMean μ‖ * ‖cornerMean ν‖ := by
  rw [pairing_inner]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem integral_potential (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun x => ∫ y, cornerKernel x y ∂ν) μ := by
  simp_rw [← inner_cornerFeature_mean]
  exact (integrable_cornerFeature μ).inner_const _

theorem scalar_mono {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≤ ν) :
    scalar μ ≤ scalar ν := by
  unfold scalar pairing
  refine le_trans (integral_mono (integral_potential μ μ) (integral_potential μ ν)
    (fun x => integral_mono_measure h (.of_forall fun _ => (cornerKernel_pos _ _).le)
      (integrable_cornerKernel _ x))) ?_
  exact integral_mono_measure h
    (.of_forall fun _ => integral_nonneg fun _ => (cornerKernel_pos _ _).le)
    (integral_potential ν ν)

def scale (c : ℝ) (μ : Measure ℝ) := ENNReal.ofReal c • μ

instance finite_scale (c : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (scale c μ) := by
  refine ⟨?_⟩
  rw [scale,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem integral_scale (μ : Measure ℝ) {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ) :
    (∫ x, f x ∂scale c μ) = c * ∫ x, f x ∂μ := by
  rw [scale,integral_smul_measure,ENNReal.toReal_ofReal hc,smul_eq_mul]

theorem mass_scale (μ : Measure ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (scale c μ).real univ = c * μ.real univ := by
  rw [measureReal_def,scale,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc]
  rfl

theorem scalar_scale (μ : Measure ℝ) {c : ℝ} (hc : 0 ≤ c) :
    scalar (scale c μ) = c^2 * scalar μ := by
  simp only [scalar,pairing,integral_scale _ hc, integral_const_mul]
  ring

theorem conv_scale (μ ν : Measure ℝ) [IsFiniteMeasure ν] {c d : ℝ} (hc : 0 ≤ c) :
    (scale c μ) ∗ (scale d ν) = scale (c*d) (μ ∗ ν) := by
  rw [scale,scale,scale,Measure.conv_smul_left,Measure.conv_smul_right,smul_smul,
    ENNReal.ofReal_mul hc]

theorem scalar_reflect (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    scalar (μ.map Neg.neg ∗ ν) = scalar (μ ∗ ν) := by
  simp only [scalar_spectral,charFun_conv,HalfZonotope.charFun_reflect,map_mul,Complex.normSq_conj]

def single (μ : Measure ℝ) : Slope := fun i j => if i = 0 ∧ j = 0 then μ else 0

instance finite_single (μ : Measure ℝ) [IsFiniteMeasure μ] (i j : Fin 2) :
    IsFiniteMeasure (single μ i j) := by unfold single; split <;> infer_instance

theorem I_single (μ : Measure ℝ) : I (single μ) = scalar μ := by
  simp [I,bracket,single,scalar,pairing,Fin.sum_univ_two]

theorem starConv_single (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    starConv (single μ) (single ν) = single (μ.map Neg.neg ∗ ν) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [starConv,single,Fin.sum_univ_two]

def Allowed (μ : Measure ℝ) :=
  Integrable xVal μ ∧ Integrable yVal μ ∧ xMass μ ≤ 1 ∧ yMass μ ≤ 1

theorem Allowed.single_admissible {μ : Measure ℝ} (h : Allowed μ) :
    Admissible 1 1 (single μ) := by
  have hx : slopeExponentialMoment μ (-1/2) ≤ 1 := by
    have he : ENNReal.ofReal (xMass μ) = slopeExponentialMoment μ (-1/2) :=
      ofReal_integral_eq_lintegral_ofReal h.1 (.of_forall fun _ => (Real.exp_pos _).le)
    rw [← he,← ENNReal.ofReal_one,ENNReal.ofReal_le_ofReal_iff zero_le_one]
    exact h.2.2.1
  have hy : slopeExponentialMoment μ (1/2) ≤ 1 := by
    have he : ENNReal.ofReal (yMass μ) = slopeExponentialMoment μ (1/2) :=
      ofReal_integral_eq_lintegral_ofReal h.2.1 (.of_forall fun _ => (Real.exp_pos _).le)
    rw [← he,← ENNReal.ofReal_one,ENNReal.ofReal_le_ofReal_iff zero_le_one]
    exact h.2.2.2
  have hz (a : ℝ) : slopeExponentialMoment 0 a = 0 := by simp [slopeExponentialMoment]
  simp only [one_div] at hy
  constructor <;> intro i <;> fin_cases i <;> simp [single,Fin.sum_univ_two,hz,hx,hy]

theorem Allowed.lower {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Allowed μ) (g : Allowed ν) : scalar (μ ∗ ν) ≤ J (scalar μ) (scalar ν) := by
  apply Region.le
  refine ⟨_,_,h.single_admissible,g.single_admissible,I_single _,I_single _,?_⟩
  rw [starConv_single,I_single,scalar_reflect]

end HeineShephard.Interaction
