module

public import HeineShephard.Planar.DualMass

/-! The sharp one-sided upper bound J(e_L,η) ≤ M_L² η. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Matrix
variable {L : ℝ} {ρ σ : Slope}

theorem vector_bound (hL : 0 < L) (h : Admissible 1 1 ρ) (he : I ρ = eBox L)
    {u v : Fin 2 → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hbound : ∀ j, v j ≤ ∑ i, u i * (ρ i j).real univ) :
    squares v ≤ M L ^ 2 * squares u := by
  have hM := M_pos hL
  have hp (i) : 0 ≤ M L * u i := mul_nonneg hM.le (hu i)
  have ht := dual_mass_bound _ v hL h he hp hv
  have hs : squares (fun i => M L * u i) = M L ^ 2 * squares u := by
    simp only [squares,mul_pow,Finset.mul_sum]
  rw [hs] at ht
  have hl : M L * squares v ≤ ∑ i, ∑ j, M L * u i * v j * (ρ i j).real univ := by
    rw [squares,Finset.mul_sum,Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    calc
      _ = M L * v j * v j := by ring
      _ ≤ M L * v j * ∑ i, u i * (ρ i j).real univ :=
        mul_le_mul_of_nonneg_left (hbound j) (mul_nonneg hM.le (hv j))
      _ = _ := by rw [Finset.mul_sum]; congr 1; ext; ring
  apply le_of_mul_le_mul_left _ hM
  linarith only [hl,ht]

theorem frequency_bound (hL : 0 < L) (h : Admissible 1 1 ρ) (he : I ρ = eBox L)
    (ξ : ℝ) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixSecondTrace ((slopeFourierMatrix ρ ξ)ᴴ * G) ≤ M L ^ 2 * matrixSecondTrace G := by
  let := h.finite
  rw [matrixSecondTrace_eq_sum,matrixSecondTrace_eq_sum, Finset.sum_comm,
    Finset.sum_comm (f := fun i j => Complex.normSq (G i j)),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simp only [Complex.normSq_eq_norm_sq]
  apply vector_bound hL h he (u := fun k => ‖G k j‖)
    (v := fun k => ‖((slopeFourierMatrix ρ ξ)ᴴ * G) k j‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  intro k
  rw [Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,Matrix.conjTranspose_apply,norm_star,mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_charFun_le ξ) (norm_nonneg _)

theorem interaction_upper (hL : 0 < L) (h : Admissible 1 1 ρ) (he : I ρ = eBox L)
    (g : Admissible 1 1 σ) : I (starConv ρ σ) ≤ M L ^ 2 * I σ := by
  let := h.finite
  let := g.finite
  rw [I_starConv,I_eq,slopeInteractionMoment,slopeSecondMoment,← integral_const_mul]
  exact integral_mono
    (integrable_slopeInteractionTrace ρ σ ((admissible_unit _).mp h) ((admissible_unit _).mp g))
    ((integrable_slopeSecondTrace σ).const_mul _)
    (fun ξ => frequency_bound hL h he ξ (slopeFourierMatrix σ ξ))

theorem eBox_range (hL : 0 < L) : eBox L ∈ Icc (0:ℝ) 2 := by
  have h := I_range (μBox_allowed hL).single_admissible
  rwa [I_single,box_scalar hL] at h

theorem J_upper (hL : 0 < L) {η : ℝ} (hη : η ∈ Icc (0:ℝ) 2) :
    J (eBox L) η ≤ M L ^ 2 * η := by
  obtain ⟨ρ,σ,h,g,he,hη',hz⟩ := J_attained (eBox_range hL) hη
  rw [← hz,← hη']
  exact interaction_upper hL h he g

end HeineShephard.Interaction
