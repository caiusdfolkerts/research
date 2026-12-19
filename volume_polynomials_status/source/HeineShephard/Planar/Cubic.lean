module

public import VolumePolynomials.HigherLiftSupport

/-! # The ternary cubic and its lift, in ordinary coefficients

Adapted from Caius Folkerts' VolumePolynomials.CubicSlice, VolumePolynomials.HigherLiftCoefficients, VolumePolynomials.HigherLiftSupport.
The four parameters in §5.1 are independent, in particular the two
coefficients b and c can differ.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Module VolumePolynomials
open scoped Pointwise BigOperators
namespace HeineShephard.Interaction

open MvPolynomial
namespace Cubic

def polynomial (R u b c : ℝ) : MvPolynomial (Fin 3) ℝ :=
  C u * X 0 ^ 2 * X 1 + C u * X 0 ^ 2 * X 2 +
  C b * X 0 * X 1 ^ 2 + C b * X 1 ^ 2 * X 2 +
  C (c * R) * X 0 * X 2 ^ 2 + C c * X 1 * X 2 ^ 2 +
  C (R + 1) * X 0 * X 1 * X 2

theorem polynomial_homogeneous (R u b c : ℝ) : (polynomial R u b c).IsHomogeneous 3 := by
  have h21 (a : ℝ) (i j : Fin 3) :
      (C a * X i ^ 2 * X j : MvPolynomial (Fin 3) ℝ).IsHomogeneous 3 := by
    simpa only [zero_add, one_mul] using
      ((isHomogeneous_C (σ := Fin 3) a).mul
        ((isHomogeneous_X ℝ i).pow 2)).mul (isHomogeneous_X ℝ j)
  have h12 (a : ℝ) (i j : Fin 3) :
      (C a * X i * X j ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 3 := by
    simpa only [zero_add, one_mul] using
      ((isHomogeneous_C (σ := Fin 3) a).mul
        (isHomogeneous_X ℝ i)).mul ((isHomogeneous_X ℝ j).pow 2)
  have h111 : (C (R + 1) * X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 3 := by
    simpa only [zero_add] using
      (((isHomogeneous_C (σ := Fin 3) (R + 1)).mul
        (isHomogeneous_X ℝ (0 : Fin 3))).mul (isHomogeneous_X ℝ (1 : Fin 3))).mul
        (isHomogeneous_X ℝ (2 : Fin 3))
  exact (((((h21 u 0 1).add (h21 u 0 2)).add (h12 b 0 1)).add
    (h21 b 1 2)).add (h12 (c * R) 0 2)).add (h12 c 1 2) |>.add h111

def coefficients (R u b c : ℝ) : Coefficients 3 3 :=
  coefficientsOfPolynomial (polynomial R u b c)

def value (R u b c : ℝ) (t : Fin 3 → ℝ) : ℝ :=
  u * t 0 ^ 2 * t 1 + u * t 0 ^ 2 * t 2 +
  b * t 0 * t 1 ^ 2 + b * t 1 ^ 2 * t 2 +
  c * R * t 0 * t 2 ^ 2 + c * t 1 * t 2 ^ 2 +
  (R + 1) * t 0 * t 1 * t 2

theorem evaluate_coefficients (R u b c : ℝ) (t : Fin 3 → ℝ) :
    evaluate (coefficients R u b c) t = value R u b c t := by
  rw [coefficients, evaluate_eq_polynomial_eval,
    coefficientPolynomial_coefficientsOfPolynomial _ (polynomial_homogeneous R u b c)]
  simp only [polynomial, value, map_add, map_mul, map_pow, eval_C, eval_X]

theorem realizes_iff (R u b c : ℝ) (K : Fin 3 → Body 3) :
    Realizes K (coefficients R u b c) ↔
      ∀ t : Fin 3 → ℝ, (∀ i, 0 ≤ t i) → volumeFunction K t = value R u b c t := by
  simp only [Realizes, evaluate_coefficients, eq_comm]

end Cubic

open VolumePolynomials.HigherLift (correction correction_pos termExponent termIndex termExponent_injective exponent_termIndex ternaryMonomial)

def polynomial (k : ℕ) (R u b c : ℝ) : MvPolynomial (Fin 3) ℝ :=
  X 0 ^ k * Cubic.polynomial R (correction k * u) b c

theorem polynomial_homogeneous (k : ℕ) (R u b c : ℝ) :
    (polynomial k R u b c).IsHomogeneous (3 + k) := by
  simpa only [polynomial, Nat.add_comm, one_mul] using
    ((isHomogeneous_X ℝ (0 : Fin 3)).pow k).mul
      (Cubic.polynomial_homogeneous R (correction k * u) b c)

def coefficients (k : ℕ) (R u b c : ℝ) : Coefficients 3 (3 + k) :=
  coefficientsOfPolynomial (polynomial k R u b c)

theorem evaluate_coefficients (k : ℕ) (R u b c : ℝ) (t : Fin 3 → ℝ) :
    evaluate (coefficients k R u b c) t =
      t 0 ^ k * Cubic.value R (correction k * u) b c t := by
  rw [coefficients, evaluate_eq_polynomial_eval,
    coefficientPolynomial_coefficientsOfPolynomial _ (polynomial_homogeneous k R u b c)]
  simp only [polynomial, map_mul, map_pow, eval_X,
    ← Cubic.evaluate_coefficients, Cubic.coefficients,
    evaluate_eq_polynomial_eval,
    coefficientPolynomial_coefficientsOfPolynomial _
      (Cubic.polynomial_homogeneous R (correction k * u) b c)]


def termCoefficient (k : ℕ) (R u b c : ℝ) : Fin 7 → ℝ :=
  ![correction k * u, correction k * u, b, b, c * R, c, R + 1]

theorem polynomial_eq_terms (k : ℕ) (R u b c : ℝ) :
    polynomial k R u b c = ∑ j : Fin 7, monomial (termExponent k j) (termCoefficient k R u b c j) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, termExponent, termCoefficient,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  simp only [← ternaryMonomial, polynomial, Cubic.polynomial,
    pow_zero, pow_one, pow_add, mul_one]
  ring

theorem coefficients_eq_terms (k : ℕ) (R u b c : ℝ) (β : MultiIndex 3 (3 + k)) :
    coefficients k R u b c β = ∑ j : Fin 7,
      if termExponent k j = exponent β then termCoefficient k R u b c j else 0 := by
  classical
  simp only [coefficients, coefficientsOfPolynomial, polynomial_eq_terms,
    coeff_sum, coeff_monomial]

theorem coefficient_termIndex (k : ℕ) (R u b c : ℝ) (j : Fin 7) :
    coefficients k R u b c (termIndex k j) = termCoefficient k R u b c j := by
  classical
  rw [coefficients_eq_terms, exponent_termIndex]
  simp only [(termExponent_injective k).eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem nonzero_coefficient_mem_terms {k : ℕ} {R u b c : ℝ}
    (β : MultiIndex 3 (3 + k)) (hβ : coefficients k R u b c β ≠ 0) :
    ∃ j : Fin 7, β = termIndex k j := by
  classical
  by_contra h
  have hne (j : Fin 7) : termExponent k j ≠ exponent β := by
    intro he
    apply h
    refine ⟨j, ?_⟩
    apply exponent_injective
    rw [exponent_termIndex]
    exact he.symm
  rw [coefficients_eq_terms] at hβ
  simp only [hne, ite_false, Finset.sum_const_zero, ne_self_iff_false] at hβ

end HeineShephard.Interaction
