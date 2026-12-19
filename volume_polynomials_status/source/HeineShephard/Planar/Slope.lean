module

public import VolumePolynomials.InteractionFourier
public import VolumePolynomials.FiniteCornerInteraction

/-!
# Corner measures and the objective in Section 5

All measures here are Borel measures on ℝ. The conditions (5.2) use nonnegative
integrals, so a divergent exponential moment cannot pass the test. Finiteness
itself follows from the two bounds. The supremum defining `J` is over measures,
with no geometric restriction. Its attainment and geometric interpretation are
proved separately.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Matrix VolumePolynomials
open scoped ENNReal MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

abbrev Slope := Matrix (Fin 2) (Fin 2) (Measure ℝ)

/-- Conditions (5.2) for widths `(w,h)`. -/
def Admissible (w h : ℝ) (ρ : Slope) : Prop :=
  (∀ i, ∑ j, slopeExponentialMoment (ρ i j) (-1 / 2) ≤ ENNReal.ofReal w) ∧
  (∀ j, ∑ i, slopeExponentialMoment (ρ i j) (1 / 2) ≤ ENNReal.ofReal h)

theorem admissible_unit (ρ : Slope) : Admissible 1 1 ρ ↔ IsAdmissibleSlopeMatrix ρ := by
  simp only [Admissible, IsAdmissibleSlopeMatrix, ENNReal.ofReal_one]

variable {w h : ℝ} {ρ σ : Slope}

theorem Admissible.row (ha : Admissible w h ρ) (i j : Fin 2) :
    slopeExponentialMoment (ρ i j) (-1 / 2) ≤ ENNReal.ofReal w :=
  (Finset.single_le_sum (f := fun j => slopeExponentialMoment (ρ i j) (-1 / 2))
    (fun _ _ => zero_le) (Finset.mem_univ j)).trans (ha.1 i)

theorem Admissible.col (ha : Admissible w h ρ) (i j : Fin 2) :
    slopeExponentialMoment (ρ i j) (1 / 2) ≤ ENNReal.ofReal h :=
  (Finset.single_le_sum (f := fun i => slopeExponentialMoment (ρ i j) (1 / 2))
    (fun _ _ => zero_le) (Finset.mem_univ i)).trans (ha.2 j)

theorem Admissible.finite (ha : Admissible w h ρ) (i j : Fin 2) :
    IsFiniteMeasure (ρ i j) := by
  have h₁ := slopeExponentialMoment_integrable ((ha.row i j).trans_lt ENNReal.ofReal_lt_top)
  have h₂ := slopeExponentialMoment_integrable ((ha.col i j).trans_lt ENNReal.ofReal_lt_top)
  have h₃ : Integrable (fun _ : ℝ => (1 : ℝ)) (ρ i j) := by
    refine (h₁.add h₂).mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [norm_one]
    rcases le_total x 0 with hx|hx
    · exact (Real.one_le_exp_iff.mpr (by nlinarith : 0 ≤ (-1 / 2) * x)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.one_le_exp_iff.mpr (by nlinarith : 0 ≤ (1 / 2) * x)).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp h₃

def pairing (μ ν : Measure ℝ) := ∫ x : ℝ, ∫ y : ℝ, cornerKernel x y ∂ν ∂μ

def bracket (ρ σ : Slope) := ∑ i, ∑ j, pairing (ρ i j) (σ i j)

/-- The quantity denoted `I(ρ)` in the paper. -/
def I (ρ : Slope) := bracket ρ ρ

/-- Reflect the slope, transpose the matrix, and multiply by convolution. -/
def starConv (ρ σ : Slope) : Slope :=
  fun i j => ∑ k : Fin 2, (ρ k i).map Neg.neg ∗ σ k j

def swapRows (ρ : Slope) : Slope := fun i j => ρ (PlanarEdges.flipCorner i) j

def Region (e f z : ℝ) : Prop :=
  ∃ ρ σ, Admissible 1 1 ρ ∧ Admissible 1 1 σ ∧ I ρ = e ∧ I σ = f ∧ I (starConv ρ σ) = z

def J (e f : ℝ) := sSup {z | Region e f z}

theorem pairing_inner (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    pairing μ ν = ⟪cornerMean μ, cornerMean ν⟫_ℝ :=
  (inner_cornerMean_mean μ ν).symm

theorem pairing_self (μ : Measure ℝ) [IsFiniteMeasure μ] :
    pairing μ μ = ‖cornerMean μ‖ ^ 2 := (norm_cornerMean_sq μ).symm

theorem pairing_nonneg (μ ν : Measure ℝ) : 0 ≤ pairing μ ν :=
  integral_nonneg fun x => integral_nonneg fun y => (cornerKernel_pos x y).le

theorem bracket_nonneg (ρ σ : Slope) : 0 ≤ bracket ρ σ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pairing_nonneg _ _

theorem I_nonneg (ρ : Slope) : 0 ≤ I ρ := bracket_nonneg ρ ρ

theorem I_swapRows (ρ : Slope) : I (swapRows ρ) = I ρ := by
  simp only [I, bracket, Fin.sum_univ_two, swapRows]
  norm_num [PlanarEdges.flipCorner]
  ring

variable (ρ σ : Slope) [∀ i j, IsFiniteMeasure (ρ i j)] [∀ i j, IsFiniteMeasure (σ i j)]

theorem I_eq (ρ : Slope) [∀ i j, IsFiniteMeasure (ρ i j)] : I ρ = slopeSecondMoment ρ := by
  simp only [slopeSecondMoment_eq_entry_energies, I, bracket, pairing_self]

theorem finite_starConv (i j : Fin 2) : IsFiniteMeasure (starConv ρ σ i j) := by
  unfold starConv
  simp only [Fin.sum_univ_two]
  infer_instance

theorem slopeFourier_starConv (ξ : ℝ) :
    slopeFourierMatrix (starConv ρ σ) ξ =
      (slopeFourierMatrix ρ ξ)ᴴ * slopeFourierMatrix σ ξ := by
  ext i j
  simp only [slopeFourierMatrix, starConv, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two]
  have ha (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      charFun (μ + ν) ξ = charFun μ ξ + charFun ν ξ := by
    simp only [charFun_apply_real]
    exact integral_add_measure (integrable_character μ ξ) (integrable_character ν ξ)
  rw [ha, charFun_conv, charFun_conv, HalfZonotope.charFun_reflect,
    HalfZonotope.charFun_reflect]
  rfl

theorem I_starConv : I (starConv ρ σ) = slopeInteractionMoment ρ σ := by
  let := finite_starConv ρ σ
  simp only [I_eq, slopeSecondMoment, slopeInteractionMoment, slopeFourier_starConv]

theorem charFun_ext {ρ σ : Slope} [∀ i j, IsFiniteMeasure (ρ i j)]
    [∀ i j, IsFiniteMeasure (σ i j)]
    (h : ∀ ξ : ℝ, slopeFourierMatrix ρ ξ = slopeFourierMatrix σ ξ) : ρ = σ := by
  ext i j : 1
  apply Measure.ext_of_charFun
  exact funext fun ξ => congrFun (congrFun (h ξ) i) j

end HeineShephard.Interaction
