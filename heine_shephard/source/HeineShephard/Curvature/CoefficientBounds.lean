module

public import HeineShephard.Curvature.MixedBounds

/-!
# The coefficient estimates of (4.8)

Ordered words encode repeated arguments of mixed volumes. Restricting a
word to the support of its multiplicity vector bounds the number of terms
in a coefficient independently of the number of bodies.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open VolumePolynomials MvPolynomial MeasureTheory ConvexBody

variable {n d : ℕ}

def multiplicity (j : Fin d → Fin n) : Fin n →₀ ℕ :=
  ∑ i, Finsupp.single (j i) 1

def words (a : MultiIndex n d) : Finset (Fin d → Fin n) :=
  Finset.univ.filter fun j => multiplicity j = exponent a

theorem word_mem_support {a : MultiIndex n d} {j : Fin d → Fin n}
    (hj : j ∈ words a) (i : Fin d) : j i ∈ (exponent a).support := by
  rw [Finsupp.mem_support_iff, ← (Finset.mem_filter.mp hj).2, multiplicity, Finsupp.finsetSum_apply]
  refine ne_of_gt (Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ i, ?_⟩)
  simp

theorem exponent_card (a : MultiIndex n d) : (exponent a).support.card ≤ d := by
  calc
    _ = ∑ _i ∈ (exponent a).support, 1 := by simp
    _ ≤ ∑ i ∈ (exponent a).support, exponent a i := by
      exact Finset.sum_le_sum fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    _ ≤ ∑ i, exponent a i := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = d := by simpa using a.property

theorem words_card (a : MultiIndex n d) : (words a).card ≤ d ^ d := by
  let f : ↥(words a) → (Fin d → ↥(exponent a).support) :=
    fun j i => ⟨j.val i, word_mem_support j.property i⟩
  have hf : Function.Injective f := by
    intro j k hjk
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun hjk i))
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin] at h
  exact h.trans (Nat.pow_le_pow_left (exponent_card a) d)

theorem volumePolynomial_words (hd : 0 < d) (K : Fin n → EBody d) :
    volumePolynomial volume K = ∑ j : Fin d → Fin n,
      monomial (multiplicity j) (mixedVolume (K ∘ j)) := by
  apply volumePolynomial_eq_of_eval
  intro t ht
  rw [volume_sum_smul_eq_sum_mixedVolume hd K t ht, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [multiplicity, monomial_sum_index, map_mul, map_prod, eval_C]
  congr 1
  exact Finset.prod_congr rfl fun i _ => eval_X (f := t) (n := j i)

theorem coefficient_words (hd : 0 < d) (K : Fin n → EBody d) (a : MultiIndex n d) :
    (volumePolynomial volume K).coeff (exponent a) =
      ∑ j ∈ words a, mixedVolume (K ∘ j) := by
  simp only [volumePolynomial_words hd K, coeff_sum, coeff_monomial, words, Finset.sum_filter]

theorem le_tolerance (d : ℕ) :
    (d : ℝ) ^ d * d * (radius d : ℝ) ^ d ≤ (tolerance d : ℝ) := by
  unfold tolerance
  push_cast
  have hR := radius_nonneg d
  calc
    _ = 1 * d * ((d : ℝ) * (radius d : ℝ)) ^ d * 1 := by rw [mul_pow]; ring
    _ ≤ _ := by
      gcongr
      · exact one_le_pow₀ (by norm_num)
      · exact one_le_pow₀ (by simp)

theorem coefficient_error (hd : 0 < d) {K L : Fin n → EBody d}
    (hK : ∀ i, WithinRadius (K i)) (hL : ∀ i, WithinRadius (L i))
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, ∀ u : Sphere d,
      |(K i).innerSupportFun u.val - (L i).innerSupportFun u.val| ≤ (radius d : ℝ) * ε)
    (a : MultiIndex n d) :
    |normalized K a - normalized L a| ≤ (tolerance d : ℝ) * ε := by
  have hκ := kappa_pos d
  have hR := radius_nonneg d
  have hw : ((words a).card : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast words_card a
  rw [normalized, normalized, coefficient_words hd, coefficient_words hd, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hκ)]
  calc
    _ ≤ (kappa d)⁻¹ * ∑ _j ∈ words a, (d : ℝ) * (ε * ((radius d : ℝ) ^ d * kappa d)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hκ.le)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      exact mixed_error hd (fun i => hK (j i)) (fun i => hL (j i)) hε (fun i => h (j i))
    _ = (words a).card * (d : ℝ) * (radius d : ℝ) ^ d * ε := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp
    _ ≤ (d : ℝ) ^ d * d * (radius d : ℝ) ^ d * ε := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_tolerance d) hε

end HeineShephard.Curvature
