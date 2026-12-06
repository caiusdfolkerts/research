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
    simpa only [evaluate_eq_polynomial_eval, coefficientPolynomial_coefficientsOfPolynomial p hp,
      volumeFunction] using hK t ht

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

theorem polynomial_zero_dim {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsVolumePolynomial (d := 0) p ↔ p = 1 := by
  constructor
  · rintro ⟨K,hK⟩
    apply MvPolynomial.funext_set (fun _ => Set.Ici (0 : ℝ)) (fun _ => Set.Ici_infinite 0)
    intro t ht
    rw [hK t (fun i => ht i (Set.mem_univ _)), volume_zero_dim]
    simp
  · rintro rfl
    refine ⟨fun _ => 0, fun t _ => ?_⟩
    simp [volume_zero_dim]

theorem polynomial_no_labels {d : ℕ} (hd : 0 < d) (p : MvPolynomial (Fin 0) ℝ)
    (hp : p.IsHomogeneous d) : IsVolumePolynomial (d := d) p ↔ p = 0 := by
  rw [isVolumePolynomial_iff_realizes p hp, mixedEntries, ordinary_fromOrdinary]
  change coefficientsOfPolynomial p ∈ VolumeLocus 0 d ↔ p = 0
  rw [volumeLocus_no_labels hd]
  constructor
  · intro h
    rw [← coefficientPolynomial_coefficientsOfPolynomial p hp, h]
    simp [coefficientPolynomial]
  · rintro rfl
    ext i
    simp [coefficientsOfPolynomial]

/-- Complete recognition in arbitrary degree and number of variables. In positive
degree with at least one label, every displayed test is an enumerable rational
quadratic inequality involving only the coefficients of the proposed polynomial. -/
theorem polynomial_iff {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous d) :
    IsVolumePolynomial (d := d) p ↔
      if d = 0 then p = 1 else if n = 0 then p = 0 else
        (∀ i, 0 ≤ mixedEntries d p i) ∧
        ∀ (k : ℕ) (J : Finset (MultiIndex n d)) (w : MultiIndex n d → ℚ) (a : ℚ) (l : ℕ),
          RationalTests.enumerate n d k = some (J,w,a,l) →
          (∑ i ∈ J, mixedEntries d p i)^2 ≤ (a : ℝ) *
            Separation.energy (fun i => (w i : ℝ)) (mixedEntries d p) := by
  by_cases hd : d = 0
  · subst d
    simpa only [ite_true] using polynomial_zero_dim p
  · rw [ite_eq_right hd]
    by_cases hn : n = 0
    · subst n
      simpa only [ite_true] using polynomial_no_labels (Nat.pos_of_ne_zero hd) p hp
    · rw [ite_eq_right hn]
      exact polynomial_iff_enumerated (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hd) p hp

end Diagonal.Geometry
