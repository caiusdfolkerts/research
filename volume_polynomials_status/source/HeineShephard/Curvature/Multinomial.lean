module

public import HeineShephard.Curvature.CoefficientBounds
public import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Ordinary monomial coefficients and repeated mixed volumes (§2)

For an index α we divide the d argument slots into successive blocks of
sizes αᵢ. All words with these multiplicities give the same mixed volume.
The coefficient of X^α in the d-th power of the sum of the variables
counts these words and supplies the factor d! / ∏ᵢ αᵢ!.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Curvature

open VolumePolynomials MvPolynomial MeasureTheory ConvexBody

variable {n d : ℕ}

/-- The index of the body occupying slot k in the list with αᵢ copies of body i. -/
def repetitions (a : MultiIndex n d) : Fin d → Fin n :=
  Sigma.fst ∘ ((finSigmaFinEquiv (n := fun i => (a.1 i : ℕ))).trans (finCongr a.2)).symm

theorem multiplicity_repetitions (a : MultiIndex n d) :
    multiplicity (repetitions a) = exponent a := by
  let e := (finSigmaFinEquiv (n := fun i => (a.1 i : ℕ))).trans (finCongr a.2)
  rw [multiplicity, ← Equiv.sum_comp e]
  change (∑ k, Finsupp.single (e.symm (e k)).1 1) = exponent a
  ext i
  simp [Finsupp.finsetSum_apply, Fintype.sum_sigma, Finsupp.single_apply]

theorem fiber_card_eq_multiplicity (j : Fin d → Fin n) (i : Fin n) :
    Fintype.card {k // j k = i} = multiplicity j i := by
  rw [Fintype.card_subtype, Finset.card_filter, multiplicity, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem repetitions_card (a : MultiIndex n d) (i : Fin n) :
    Fintype.card {k // repetitions a k = i} = (a.1 i : ℕ) := by
  rw [fiber_card_eq_multiplicity, multiplicity_repetitions, exponent_apply]

theorem words_card_multinomial (a : MultiIndex n d) :
    (words a).card = Nat.multinomial Finset.univ (exponent a) := by
  have hs : (exponent a).sum (fun _ m => m) = d := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact a.2
  have h := coeff_sum_X_pow_of_fintype (R := ℕ) (exponent a) d
  rw [ite_eq_left hs, Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _),
    Fintype.sum_pow, coeff_sum] at h
  have hp (j : Fin d → Fin n) :
      (∏ i, X (j i) : MvPolynomial (Fin n) ℕ) = monomial (multiplicity j) 1 :=
    (monomial_sum_one _ _).symm
  simp_rw [hp, coeff_monomial] at h
  rwa [words, Finset.card_filter]

theorem words_card_factorial (a : MultiIndex n d) :
    ((words a).card : ℝ) = (d.factorial : ℝ) / ∏ i, ((a.1 i : ℕ).factorial : ℝ) := by
  have hs : ∑ i, exponent a i = d := a.2
  have h := Nat.multinomial_spec Finset.univ (exponent a)
  rw [hs, ← words_card_multinomial, mul_comm] at h
  apply (eq_div_iff (by positivity)).mpr
  exact_mod_cast h

theorem mixedVolume_word (K : Fin n → EBody d) {a : MultiIndex n d} {j : Fin d → Fin n}
    (hj : j ∈ words a) : mixedVolume (K ∘ j) = mixedVolume (K ∘ repetitions a) := by
  let f (i : Fin n) : {k // j k = i} ≃ {k // repetitions a k = i} :=
    Fintype.equivOfCardEq (by
      rw [fiber_card_eq_multiplicity, (Finset.mem_filter.mp hj).2, repetitions_card, exponent_apply])
  have he : (K ∘ repetitions a) ∘ Equiv.ofFiberEquiv f = K ∘ j := by
    funext k
    exact congrArg K (Equiv.ofFiberEquiv_map f k)
  rw [← he, mixedVolume_comp_perm]

/-- The displayed identity at the start of §2 in Euclidean space. -/
theorem coefficient_multinomial (hd : 0 < d) (K : Fin n → EBody d) (a : MultiIndex n d) :
    (volumePolynomial volume K).coeff (exponent a) =
      (d.factorial : ℝ) / (∏ i, ((a.1 i : ℕ).factorial : ℝ)) *
        mixedVolume (K ∘ repetitions a) := by
  rw [coefficient_words hd, ← words_card_factorial, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun _ hj => mixedVolume_word K hj

/-- The same identity for every array realized in (1.1). The map to Euclidean
space keeps the original coordinates and preserves Lebesgue measure. -/
theorem realizes_multinomial (hd : 0 < d) {K : Fin n → Body d} {c : Coefficients n d}
    (h : Realizes K c) (a : MultiIndex n d) :
    c a = (d.factorial : ℝ) / (∏ i, ((a.1 i : ℕ).factorial : ℝ)) *
      mixedVolume (fun k => toEuclid (K (repetitions a k))) := by
  have hpoly : volumePolynomial volume (fun i => toEuclid (K i)) = coefficientPolynomial c := by
    apply volumePolynomial_eq_of_eval
    intro t ht
    rw [← evaluate_eq_polynomial_eval, h t ht, ← toEuclid_sum, realVolume_toEuclid]
    rfl
  rw [← coefficientPolynomial_coeff c a, ← hpoly]
  exact coefficient_multinomial hd _ a

end HeineShephard.Curvature
