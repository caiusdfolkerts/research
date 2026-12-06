module

public import Diagonal.Geometry.Mesh
public import Diagonal.Geometry.Endpoints
public import Diagonal.Geometry.Rationality

@[expose] public section

/-! # The polynomial formulation, with literal evaluation at all nonnegative weights -/

open VolumePolynomials
open scoped BigOperators

noncomputable section

namespace Diagonal.Geometry

def IsVolumePolynomial {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ K : Fin n → Body d, ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) →
    MvPolynomial.eval t p = bodyVolume (weightedSum K t)

def mixedEntries {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) : Coefficients n d :=
  fromOrdinary (coefficientsOfPolynomial p)

theorem isVolumePolynomial_iff_realizes {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous d) :
    IsVolumePolynomial (d := d) p ↔ ∃ K : Fin n → Body d, Realizes K (ordinary (mixedEntries d p)) := by
  rw [mixedEntries, ordinary_fromOrdinary]
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨K, realizes_of_homogeneous_polynomial K p hp hK⟩
  · rintro ⟨K, hK⟩
    refine ⟨K, fun t ht => ?_⟩
    simpa only [evaluate_eq_polynomial_eval, coefficientPolynomial_coefficientsOfPolynomial p hp]
      using hK t ht

theorem polynomial_iff_sharp {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous d) :
    IsVolumePolynomial (d := d) p ↔
      (∀ α, 0 ≤ mixedEntries d p α) ∧
      ∀ (J : Finset (MultiIndex n d)) (w : MultiIndex n d → ℚ), (∀ i, 0 < w i) →
        (∑ i ∈ J, mixedEntries d p i)^2 ≤ sharpConstant n d J (fun i => (w i : ℝ)) *
          Separation.energy (fun i => (w i : ℝ)) (mixedEntries d p) :=
  (isVolumePolynomial_iff_realizes p hp).trans (realizes_iff_sharp_diagonals hn hd _)

theorem polynomial_iff_enumerated {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous d) :
    IsVolumePolynomial (d := d) p ↔ (∀ i, 0 ≤ mixedEntries d p i) ∧
      ∀ (k : ℕ) (J : Finset (MultiIndex n d)) (w : MultiIndex n d → ℚ) (a : ℚ) (l : ℕ),
        RationalTests.enumerate n d k = some (J,w,a,l) →
        (∑ i ∈ J, mixedEntries d p i)^2 ≤ (a : ℝ) *
          Separation.energy (fun i => (w i : ℝ)) (mixedEntries d p) :=
  (isVolumePolynomial_iff_realizes p hp).trans (RationalTests.realizes_iff_enumerated hn hd _)

end Diagonal.Geometry
