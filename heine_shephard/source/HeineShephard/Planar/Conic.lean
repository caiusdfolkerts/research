module

public import HeineShephard.Planar.Gram
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Conic reduction with indices retained

The two orders matter for (3.2), so the output assigns new nonnegative
weights to the original indices. No new points of the ambient space are used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Module
namespace HeineShephard.Planar

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem positive_relation (s : Finset ι) (x : ι → E)
    (h : ¬LinearIndepOn ℝ x (s : Set ι)) :
    ∃ g : ι → ℝ, (∑ i ∈ s, g i • x i) = 0 ∧ ∃ i ∈ s, 0 < g i := by
  rw [linearIndepOn_finset_iff] at h
  push Not at h
  obtain ⟨g, hg, i, hi, hn⟩ := h
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact ⟨fun j => -(g j), by simp [neg_smul, hg], i, hi, neg_pos.mpr hlt⟩
  · exact ⟨g, hg, i, hi, hgt⟩

/-- The conic Carathéodory bound in the finite-support case. -/
theorem conic_reduce [Fintype ι] (x : ι → E) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧
      (univ.filter (fun i => 0 < v i)).card ≤ finrank ℝ E ∧
      (∑ i, v i • x i) = ∑ i, w i • x i := by
  classical
  suffices aux : ∀ s : Finset ι, ∀ a : ι → ℝ, (∀ i ∈ s, 0 ≤ a i) →
      ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧
        (univ.filter (fun i => 0 < v i)).card ≤ finrank ℝ E ∧
        (∑ i, v i • x i) = ∑ i ∈ s, a i • x i from aux univ w (fun i _ => hw i)
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro a ha
    by_cases h : LinearIndepOn ℝ x (s : Set ι)
    · refine ⟨fun i => if i ∈ s then a i else 0, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i ∈ s
        · simpa only [ite_eq_left hi] using ha i hi
        · simp [hi]
      · have sub : univ.filter (fun i => 0 < if i ∈ s then a i else 0) ⊆ s := by
          intro i hi
          by_contra hn
          simp [hn] at hi
        exact (card_le_card sub).trans (by simpa using h.fintype_card_le_finrank)
      · simp only [ite_smul, zero_smul, ← sum_filter, filter_mem_eq_inter, univ_inter]
    obtain ⟨g, hrel, j, hj, hgj⟩ := positive_relation s x h
    let t := s.filter (fun i => 0 < g i)
    obtain ⟨i, hi, hiMin⟩ := t.exists_min_image (fun i => a i / g i)
      ⟨j, mem_filter.mpr ⟨hj, hgj⟩⟩
    obtain ⟨his, hgi⟩ := mem_filter.mp hi
    let b (k : ι) := a k - a i / g i * g k
    have hb (k : ι) (hk : k ∈ s.erase i) : 0 ≤ b k := by
      have hks := (mem_erase.mp hk).2
      apply sub_nonneg.mpr
      by_cases hkg : 0 < g k
      · exact (le_div_iff₀ hkg).mp (hiMin k (mem_filter.mpr ⟨hks, hkg⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (ha i his) hgi.le)
          (le_of_not_gt hkg)).trans (ha k hks)
    have hbi : b i = 0 := by simp [b, hgi.ne']
    obtain ⟨v, hv, card, hsum⟩ := ih (s.erase i) (erase_ssubset his) b hb
    refine ⟨v, hv, card, hsum.trans ?_⟩
    rw [sum_erase _ (by rw [hbi, zero_smul])]
    simp only [b, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hrel, smul_zero, sub_zero]

end HeineShephard.Planar
