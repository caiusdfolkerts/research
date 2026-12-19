module

public import HeineShephard.Operator.SecondDerivative
public import HeineShephard.Operator.Price

/-!
# The two eigenvalue derivative identities of Lemma 5.6

The perturbation argument uses the mean-one normalization. Rescaling to
an L²-unit vector recovers the two coefficients in the paper, including
the factor eight on the projected resolvent term.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

variable {L : ℝ} {h : H} {f : Signal L}

theorem Principal.variations (hf : Principal h f) (hL : long L) (hh : tiny h) (d : H) :
    fderiv ℝ (peak L) h d * ‖f‖^2 = 2 * ⟪mixedOperator L h d f,f⟫ ∧
    fderiv ℝ (fderiv ℝ (peak L)) h d d * ‖f‖^2 =
      2 * ‖changeMap L d f‖^2 +
        8 * ⟪mixedOperator L h d f,reduced f hL hh.small (mixedOperator L h d f)⟫ := by
  obtain ⟨F,hf',ha,he,hp⟩ := hf.analytic_family hL hh
  subst f
  exact ⟨Variation.eigenvalue_deriv ha hp he d,
    Variation.eigenvalue_second hL hh.small ha hp he d⟩

def unitVector (f : Signal L) := ‖f‖⁻¹ • f

theorem Principal.unit_norm (hf : Principal h f) : ‖unitVector f‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℝ) hf.nonzero

/-- The derivatives of the top eigenvalue with L equal to 2r, C the mixed
compressed operator, P the orthogonal projection off f, and R the reduced
resolvent. The convolution norm is the integral of its square on ℝ. -/
theorem Principal.derivative_formulas (hf : Principal h f) (hL : long L) (hh : tiny h)
    (d : H) :
    let u := unitVector f
    let C := mixedOperator L h d
    let P := offPrincipal f
    let R := reduced f hL hh.small
    ‖u‖ = 1 ∧
    (∀ y : Signal L, Spectral.Q L h u y = peak L h * ⟪u,y⟫) ∧
    fderiv ℝ (peak L) h d = 2 * ⟪u,C u⟫ ∧
    fderiv ℝ (fderiv ℝ (peak L)) h d d =
      2 * sqNorm (conv u.val d.val) + 8 * ⟪P (C u),R (P (C u))⟫ := by
  obtain ⟨hd,hs⟩ := hf.variations hL hh d
  have hn := norm_pos_iff.mpr hf.nonzero
  refine ⟨hf.unit_norm,?_,?_,?_⟩
  · intro y
    rw [unitVector,map_smul,smul_apply,smul_eq_mul,hf.Q,real_inner_smul_left f y _]
    ring
  · rw [real_inner_comm,unitVector,map_smul,real_inner_smul_left (mixedOperator L h d f) _ (‖f‖⁻¹),
      real_inner_smul_right (mixedOperator L h d f) _ (‖f‖⁻¹)]
    field_simp
    linarith
  · rw [← changeMap_norm_sq,hf.projected_form,unitVector,map_smul,map_smul,map_smul,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left (mixedOperator L h d f) _ (‖f‖⁻¹),
      real_inner_smul_right (mixedOperator L h d f) _ (‖f‖⁻¹)]
    field_simp
    linarith

/-- Uniform constants in Dℓ[d] = O(b₁‖d‖) and D²ℓ[d,d] = O(b₁‖d‖²). -/
theorem Principal.derivative_estimates (hf : Principal h f) (hL : long L) (hh : tiny h)
    (d : H) :
    |fderiv ℝ (peak L) h d| ≤ 20000 * ‖d‖ * firstLoss L h ∧
    |fderiv ℝ (fderiv ℝ (peak L)) h d d| ≤ 2400000000 * ‖d‖^2 * firstLoss L h := by
  obtain ⟨hd,hs⟩ := hf.variations hL hh d
  obtain ⟨h₁,h₂⟩ := variation_bounds symbol_laws base_transform hL hh d f
  have ht := hf.reduced_term hL hh d
  have hp := (hf.reduced_bounds hL hh.small (mixedOperator L h d f)).1
  rw [variation_mixed,← hd,abs_mul,abs_of_nonneg (sq_nonneg ‖f‖),hf.loss] at h₁
  rw [hf.loss] at h₂ ht
  have hn := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf.nonzero)
  constructor
  · exact le_of_mul_le_mul_right (by linarith) hn
  apply le_of_mul_le_mul_right _ hn
  rw [← abs_of_nonneg (sq_nonneg ‖f‖),← abs_mul,hs]
  rw [abs_of_nonneg (by positivity),abs_of_nonneg hn.le]
  linarith only [h₂,ht]

end HeineShephard.Spectral
