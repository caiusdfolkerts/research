module

public import HeineShephard.Planar.Slope
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! The kernel representation and Cauchy–Schwarz for finite signed matrix measures. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Matrix VolumePolynomials
open scoped ENNReal MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

/-- The bracket with the paper's signed-measure interpretation. -/
def signedBracket (ρ σ : Matrix (Fin 2) (Fin 2) (SignedMeasure ℝ)) :=
  ∑ i, ∑ j, ∫ᵛ x, (∫ᵛ y, cornerKernel x y ∂<•(σ i j)) ∂<•(ρ i j)

theorem signedPairing (μ ν : SignedMeasure ℝ) :
    (∫ᵛ x, (∫ᵛ y, cornerKernel x y ∂<•ν) ∂<•μ) =
      ⟪cornerSignedMean μ, cornerSignedMean ν⟫_ℝ := by
  have hint (κ : Measure ℝ) [IsFiniteMeasure κ] :
      Integrable (fun x => signedRealIntegral ν (cornerKernel x)) κ := by
    simp_rw [← inner_cornerFeature_signedMean]
    exact (integrable_cornerFeature κ).inner_const (cornerSignedMean ν)
  have he (x : ℝ) : (∫ᵛ y, cornerKernel x y ∂<•ν) = signedRealIntegral ν (cornerKernel x) :=
    (signedRealIntegral_eq_vectorIntegral ν (cornerKernel x)
      (integrable_cornerKernel _ x) (integrable_cornerKernel _ x)).symm
  simp_rw [he]
  rw [← signedRealIntegral_eq_vectorIntegral μ _ (hint _) (hint _)]
  simp_rw [← inner_cornerFeature_signedMean]
  exact signedRealIntegral_inner_cornerFeature μ _

theorem matrixCS {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : Fin 2 → Fin 2 → H) :
    (∑ i, ∑ j, ⟪u i j, v i j⟫_ℝ) ^ 2 ≤
      (∑ i, ∑ j, ⟪u i j, u i j⟫_ℝ) * (∑ i, ∑ j, ⟪v i j, v i j⟫_ℝ) := by
  simp only [real_inner_self_eq_norm_sq, ← Fintype.sum_prod_type']
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin 2 × Fin 2 => ‖u p.1 p.2‖) (fun p => ‖v p.1 p.2‖))
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => abs_real_inner_le_norm _ _)

theorem signedCS (ρ σ : Matrix (Fin 2) (Fin 2) (SignedMeasure ℝ)) :
    (signedBracket ρ σ) ^ 2 ≤ signedBracket ρ ρ * signedBracket σ σ := by
  simp only [signedBracket, signedPairing]
  exact matrixCS (fun i j => cornerSignedMean (ρ i j)) (fun i j => cornerSignedMean (σ i j))

theorem bracketCS (ρ σ : Slope) [∀ i j, IsFiniteMeasure (ρ i j)]
    [∀ i j, IsFiniteMeasure (σ i j)] :
    (bracket ρ σ) ^ 2 ≤ I ρ * I σ := by
  simp only [I, bracket, pairing_inner]
  exact matrixCS (fun i j => cornerMean (ρ i j)) (fun i j => cornerMean (σ i j))

/-- The negative exponent convention used in (5.3). -/
def fourier (ν : SignedMeasure ℝ) (ξ : ℝ) :=
  ∫ᵛ s : ℝ, Complex.exp (-(s : ℂ) * ξ * Complex.I) ∂<•ν

theorem fourier_neg (ν : SignedMeasure ℝ) (ξ : ℝ) :
    fourier ν ξ = signedSlopeFourier ν (-ξ) := by
  unfold fourier signedSlopeFourier
  congr 1
  funext s
  rw [Complex.ofReal_neg]
  congr 1
  ring

theorem fourier_normSq (ν : SignedMeasure ℝ) (ξ : ℝ) :
    Complex.normSq (fourier ν ξ) = Complex.normSq (signedSlopeFourier ν ξ) := by
  simp only [fourier_neg, signedSlopeFourier_jordan, charFun_neg, ← map_sub,
    Complex.normSq_conj]

theorem integrable_fourier_normSq (ν : SignedMeasure ℝ) :
    Integrable (fun ξ => Complex.normSq (fourier ν ξ)) cornerSpectralMeasure := by
  simp only [fourier_normSq, signedSlopeFourier_jordan, complex_normSq_sub_eq]
  exact ((integrable_spectral_normSq _).sub
    ((integrable_real_spectral_pairing _ _).const_mul 2)).add (integrable_spectral_normSq _)

theorem signed_fourier (ρ : Matrix (Fin 2) (Fin 2) (SignedMeasure ℝ)) :
    signedBracket ρ ρ =
      ∫ ξ : ℝ, ∑ i, ∑ j, Complex.normSq (fourier (ρ i j) ξ) ∂cornerSpectralMeasure := by
  rw [integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_fourier_normSq (ρ i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => integrable_fourier_normSq (ρ i j)]
  simp only [← cornerSignedEnergy_eq_double_vectorIntegral, fourier_normSq,
    cornerSignedEnergy_eq_spectral]

/-- Zero distance of two kernel means forces equality of the actual measures. -/
theorem mean_injective {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : cornerMean μ = cornerMean ν) : μ = ν := by
  have hint : Integrable (fun ξ => Complex.normSq (charFun μ ξ - charFun ν ξ))
      cornerSpectralMeasure := by
    simp only [complex_normSq_sub_eq]
    exact ((integrable_spectral_normSq _).sub
      ((integrable_real_spectral_pairing _ _).const_mul 2)).add (integrable_spectral_normSq _)
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => Complex.normSq_nonneg _) hint).mp
    (by rw [corner_spectral_difference_energy, h, sub_self, norm_zero]; norm_num)
  apply Measure.ext_of_charFun
  apply (Continuous.ae_eq_iff_eq (volume : Measure ℝ) continuous_charFun continuous_charFun).mp
  rw [cornerSpectralMeasure_density, Filter.EventuallyEq, ae_withDensity_iff (by fun_prop)] at hz
  filter_upwards [hz] with ξ hξ
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (hξ (ne_of_gt (by positivity))))

theorem bracket_ext {ρ σ : Slope} [∀ i j, IsFiniteMeasure (ρ i j)]
    [∀ i j, IsFiniteMeasure (σ i j)]
    (h : I ρ - 2 * bracket ρ σ + I σ = 0) : ρ = σ := by
  have ht : ∑ i, ∑ j, ‖cornerMean (ρ i j) - cornerMean (σ i j)‖ ^ 2 = 0 := by
    simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    simpa only [I, bracket, pairing_inner, real_inner_self_eq_norm_sq] using h
  ext i j : 1
  apply mean_injective
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
      ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp ht i (Finset.mem_univ _))
      j (Finset.mem_univ _))

end HeineShephard.Interaction
