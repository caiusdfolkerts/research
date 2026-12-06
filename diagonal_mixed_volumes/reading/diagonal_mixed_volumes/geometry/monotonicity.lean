module

public import volume_polynomials

@[expose] public section

/-! # Coordinatewise monotonicity of every ordinary coefficient

The polynomial identity below sums over ordered words. Taking a coefficient
retains a finite sum of mixed volumes with the indicated multiplicities.
Thus pointwise inclusion of the bodies increases every coefficient separately.
-/

open Set VolumePolynomials MeasureTheory MvPolynomial
open scoped BigOperators

noncomputable section

namespace Diagonal.Geometry

def wordExponent {n d : ℕ} (p : Fin d → Fin n) : Fin n →₀ ℕ :=
  ∑ j, Finsupp.single (p j) 1

theorem wordPolynomial_identity {n d : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} (hc : Realizes K c) :
    coefficientPolynomial c =
      ∑ p : Fin d → Fin n, MvPolynomial.monomial (wordExponent p)
        (mixedVolume volume (fun j => K (p j))) := by
  classical
  apply MvPolynomial.funext_set (fun _ => Set.Ici (0 : ℝ)) (fun _ => Set.Ici_infinite 0)
  intro t ht
  have ht' : ∀ i, 0 ≤ t i := fun i => ht i (Set.mem_univ _)
  have he := mixedVolume_weighted_sum_expansion volume (d := d) K t ht'
  rw [mixedVolume_diagonal volume (by simp [Space])] at he
  rw [← evaluate_eq_polynomial_eval, hc t ht']
  change volume.real (↑(∑ i, t i • K i) : Set (Space d)) = _
  rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [wordExponent, MvPolynomial.monomial_sum_index]
  change _ = MvPolynomial.eval t (C _ * ∏ j, X (p j))
  simp [mul_comm]

theorem ordinary_coefficients_mono {n d : ℕ} (hd : 0 < d) {K P : Fin n → Body d}
    {c e : Coefficients n d} (hc : Realizes K c) (he : Realizes P e)
    (hKP : ∀ i, K i ≤ P i) (α : MultiIndex n d) : c α ≤ e α := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [← coefficientPolynomial_coeff c α, ← coefficientPolynomial_coeff e α,
    wordPolynomial_identity hc, wordPolynomial_identity he]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  apply Finset.sum_le_sum
  intro p _
  split_ifs
  · exact mixedVolume_mono_all volume (by simp [Space]) _ _ (fun j => hKP (p j))
  · exact le_rfl

end Diagonal.Geometry
