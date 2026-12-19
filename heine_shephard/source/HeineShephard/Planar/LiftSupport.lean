module

public import HeineShephard.Planar.Cubic
public import VolumePolynomials.HigherLiftFrame

/-! # Dimensions and the complementary subspace

Adapted from Caius Folkerts' VolumePolynomials.HigherLiftSupport, VolumePolynomials.HigherLiftFrame.
The four parameters in §5.1 are independent, in particular the two
coefficients b and c can differ.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Module VolumePolynomials
open scoped Pointwise BigOperators
namespace HeineShephard.Interaction

open VolumePolynomials.HigherLift (correction correction_pos termExponent termIndex termIndex_apply
  affineDimension_eq_linearHull exists_complement_inside)

theorem dimensions_of_realization {k : ℕ} {R u b c : ℝ} (hu : 0 < u) (hb : 0 < b) (hc : 0 < c) (hR : 0 < R)
    {K : Fin 3 → Body (3 + k)} (hK : Realizes K (coefficients k R u b c)) :
    affineDimension (K 0) = k + 2 ∧ affineDimension (K 1) = 2 ∧
      affineDimension (K 2) = 2 ∧ affineDimension (K 1 + K 2) = 3 ∧
      affineDimension (K 0 + K 1) = 3 + k ∧
      affineDimension (K 0 + K 2) = 3 + k := by
  have hpos0 : 0 < coefficients k R u b c (termIndex k 0) := by
    rw [coefficient_termIndex]
    simpa only [termCoefficient, Matrix.cons_val_zero] using
      mul_pos (correction_pos k) hu
  have hpos1 : 0 < coefficients k R u b c (termIndex k 1) := by
    rw [coefficient_termIndex]
    change 0 < correction k * u
    exact mul_pos (correction_pos k) hu
  have hpos2 : 0 < coefficients k R u b c (termIndex k 2) := by
    rw [coefficient_termIndex]
    exact hb
  have hpos3 : 0 < coefficients k R u b c (termIndex k 3) := by
    rw [coefficient_termIndex]
    exact hb
  have hpos4 : 0 < coefficients k R u b c (termIndex k 4) := by
    rw [coefficient_termIndex]
    exact mul_pos hc hR
  have h0 := degree_dimension_eq_of_support_bound hK ({0} : Finset (Fin 3))
    (m := k + 2) (by
      intro β hβ
      obtain ⟨j, rfl⟩ := nonzero_coefficient_mem_terms β hβ
      fin_cases j <;> simp [partialExponent, termIndex_apply, termExponent])
    ⟨termIndex k 0, hpos0, by simp [partialExponent, termExponent]⟩
  have h1 := degree_dimension_eq_of_support_bound hK ({1} : Finset (Fin 3))
    (m := 2) (by
      intro β hβ
      obtain ⟨j, rfl⟩ := nonzero_coefficient_mem_terms β hβ
      fin_cases j <;> simp [partialExponent, termIndex_apply, termExponent])
    ⟨termIndex k 2, hpos2, by simp [partialExponent, termExponent]⟩
  have h2 := degree_dimension_eq_of_support_bound hK ({2} : Finset (Fin 3))
    (m := 2) (by
      intro β hβ
      obtain ⟨j, rfl⟩ := nonzero_coefficient_mem_terms β hβ
      fin_cases j <;> simp [partialExponent, termIndex_apply, termExponent])
    ⟨termIndex k 4, hpos4, by simp [partialExponent, termExponent]⟩
  have h12 := degree_dimension_eq_of_support_bound hK ({1, 2} : Finset (Fin 3))
    (m := 3) (by
      intro β hβ
      obtain ⟨j, rfl⟩ := nonzero_coefficient_mem_terms β hβ
      fin_cases j <;> simp [partialExponent, termIndex_apply, termExponent])
    ⟨termIndex k 3, hpos3, by simp [partialExponent, termExponent]⟩
  have h01 := degree_dimension_eq_of_support_bound hK ({0, 1} : Finset (Fin 3))
    (m := 3 + k) (by
      intro β hβ
      obtain ⟨j, rfl⟩ := nonzero_coefficient_mem_terms β hβ
      fin_cases j <;> simp [partialExponent, termIndex_apply, termExponent] <;> omega)
    ⟨termIndex k 0, hpos0, by simp [partialExponent, termExponent]; omega⟩
  have h02 := degree_dimension_eq_of_support_bound hK ({0, 2} : Finset (Fin 3))
    (m := 3 + k) (by
      intro β hβ
      obtain ⟨j, rfl⟩ := nonzero_coefficient_mem_terms β hβ
      fin_cases j <;> simp [partialExponent, termIndex_apply, termExponent] <;> omega)
    ⟨termIndex k 1, hpos1, by simp [partialExponent, termExponent]; omega⟩
  simp only [partialBodySum, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at h0 h1 h2 h12 h01 h02
  exact ⟨h0, h1, h2, h12, h01, h02⟩

theorem centered_dimensions {k : ℕ} {R u b c : ℝ} (hu : 0 < u) (hb : 0 < b) (hc : 0 < c) (hR : 0 < R)
    {K : Fin 3 → Body (3 + k)} (hK : Realizes K (coefficients k R u b c))
    (h0 : ∀ i, (0 : Space (3 + k)) ∈ K i) :
    finrank ℝ (linearHull (K 0)) = k + 2 ∧
      finrank ℝ (linearHull (K 1)) = 2 ∧ finrank ℝ (linearHull (K 2)) = 2 ∧
      finrank ℝ ((linearHull (K 1) ⊔ linearHull (K 2)) : Submodule ℝ (Space (3 + k))) = 3 ∧
      linearHull (K 0) ⊔ linearHull (K 1) = ⊤ ∧
      linearHull (K 0) ⊔ linearHull (K 2) = ⊤ := by
  obtain ⟨hd0, hd1, hd2, hd12, hd01, hd02⟩ := dimensions_of_realization hu hb hc hR hK
  rw [affineDimension_eq_linearHull _ (h0 0)] at hd0
  rw [affineDimension_eq_linearHull _ (h0 1)] at hd1
  rw [affineDimension_eq_linearHull _ (h0 2)] at hd2
  rw [affineDimension_eq_linearHull _ (zero_mem_body_add (h0 1) (h0 2)),
    linearHull_add (h0 1) (h0 2)] at hd12
  have hfull (i : Fin 3) (hi : affineDimension (K 0 + K i) = 3 + k) :
      linearHull (K 0) ⊔ linearHull (K i) = ⊤ := by
    rw [affineDimension_eq_linearHull _ (zero_mem_body_add (h0 0) (h0 i)),
      linearHull_add (h0 0) (h0 i)] at hi
    apply Submodule.eq_top_of_finrank_eq
    simpa [Space] using hi
  exact ⟨hd0, hd1, hd2, hd12, hfull 1 hd01, hfull 2 hd02⟩

theorem lifted_subspaces {k : ℕ} {R u b c : ℝ} (hu : 0 < u) (hb : 0 < b) (hc : 0 < c) (hR : 0 < R)
    {K : Fin 3 → Body (3 + k)} (hK : Realizes K (coefficients k R u b c))
    (h0 : ∀ i, (0 : Space (3 + k)) ∈ K i) :
    ∃ U : Submodule ℝ (Space (3 + k)),
      U ≤ linearHull (K 0) ∧
      IsCompl (linearHull (K 1) ⊔ linearHull (K 2)) U ∧
      finrank ℝ U = k ∧
      finrank ℝ ((linearHull (K 0) ⊓ (linearHull (K 1) ⊔ linearHull (K 2))) :
        Submodule ℝ (Space (3 + k))) = 2 ∧
      (linearHull (K 0) ⊓ (linearHull (K 1) ⊔ linearHull (K 2))) ⊔ U = linearHull (K 0) := by
  obtain ⟨hdH, hdB, hdC, hdW, hHB, hHC⟩ := centered_dimensions hu hb hc hR hK h0
  let H := linearHull (K 0)
  let W := linearHull (K 1) ⊔ linearHull (K 2)
  have hHW : H ⊔ W = ⊤ := by
    change linearHull (K 0) ⊔ (linearHull (K 1) ⊔ linearHull (K 2)) = ⊤
    rw [← sup_assoc, hHB, top_sup_eq]
  have hdE : finrank ℝ ((H ⊓ W) : Submodule ℝ (Space (3 + k))) = 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq H W
    rw [hHW] at h
    have htop : finrank ℝ (⊤ : Submodule ℝ (Space (3 + k))) = 3 + k := by simp [Space]
    change finrank ℝ H = k + 2 at hdH
    change finrank ℝ W = 3 at hdW
    rw [htop, hdH, hdW] at h
    omega
  obtain ⟨U, hUH, hWU, hsplit⟩ := exists_complement_inside H W hHW
  have hdU : finrank ℝ U = k := by
    have h := Submodule.finrank_add_eq_of_isCompl hWU
    change finrank ℝ W = 3 at hdW
    rw [hdW] at h
    have hspace : finrank ℝ (Space (3 + k)) = 3 + k := by simp [Space]
    rw [hspace] at h
    omega
  exact ⟨U, hUH, hWU, hdU, hdE, hsplit⟩

end HeineShephard.Interaction
