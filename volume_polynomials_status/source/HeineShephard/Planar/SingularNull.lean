module

public import HeineShephard.Planar.Chord

/-! # Singular four-body matrices with a null diagonal entry -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
open VolumePolynomials.PlanarMixedForm
namespace HeineShephard.Planar

variable {B : Mat 4} {s : Fin 4}

theorem four_zero_row (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hz : ∀ i, B s i = 0) : Realized B := by
  obtain ⟨K,hK⟩ := heine_realize (n := 3) le_rfl (symm_reindex hb s.succAbove)
    (hn.reindex _) (hi.reindex _)
  refine ⟨s.insertNth 0 K, ?_⟩
  ext i j
  have hz' (i) : B i s = 0 := (symm_entry hb _ _).trans (hz i)
  have he (a b) : mixedMatrix K a b = B (s.succAbove a) (s.succAbove b) :=
    congrFun (congrFun hK a) b
  cases i using Fin.succAboveCases s <;> cases j using Fin.succAboveCases s
  · simp [mixedMatrix_apply, hz]
  · simp [mixedMatrix_apply, hz]
  · simp [mixedMatrix_apply, hz']
  · simpa only [mixedMatrix_apply, Fin.insertNth_apply_succAbove] using he _ _

theorem singular_null (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hd : B.det = 0) (ht : Triangle B) (hs : B s s = 0) : Realized B := by
  classical
  by_cases h0 : ∀ j, B s j = 0
  · exact four_zero_row hb hn hi h0
  obtain ⟨j, hj⟩ := not_forall.mp h0
  have hp : 0 < B s j := (hn s j).lt_of_ne (Ne.symm hj)
  obtain ⟨z,d,he⟩ := null_coordinates hb hi hd s j hs hp
  have hz (i : Fin 4) (h : B s i = 0) : d i = 0 ∧ 0 ≤ z i := by
    have hii := hn i i
    rw [he i i, h, zero_mul, mul_zero, zero_add, zero_sub] at hii
    have hd' : d i = 0 := by nlinarith only [hii]
    have hij := hn i j
    rw [he i j, h, hd', zero_mul, zero_mul, zero_add, sub_zero] at hij
    exact ⟨hd', nonneg_of_mul_nonneg_left hij hp⟩
  let S := univ.filter fun k => 0 < B s k
  have hS : S.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  let x i := d i / B s i
  obtain ⟨a,haS,hmin⟩ := S.exists_min_image x hS
  obtain ⟨b,hbS,hmax⟩ := S.exists_max_image x hS
  have ha := (mem_filter.mp haS).2
  have hb' := (mem_filter.mp hbS).2
  have hl (i : Fin 4) : x a * B s i ≤ d i := by
    rcases (hn s i).eq_or_lt with h | h
    · rw [← h, (hz i h.symm).1, mul_zero]
    · exact (le_div_iff₀ h).mp (hmin i (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hr (i : Fin 4) : d i ≤ x b * B s i := by
    rcases (hn s i).eq_or_lt with h | h
    · rw [← h, (hz i h.symm).1, mul_zero]
    · exact (div_le_iff₀ h).mp (hmax i (mem_filter.mpr ⟨mem_univ _,h⟩))
  apply chord_realize (B s) z d (x a) (x b) he (hn s) hl hr
  rcases (hmin b hbS).eq_or_lt with h | h
  · intro i
    have hdi : d i = x a * B s i := le_antisymm ((hr i).trans_eq (by rw [h])) (hl i)
    rcases (hn s i).eq_or_lt with hsi | hsi
    · rw [(hz i hsi.symm).1, ← hsi]
      linarith only [(hz i hsi.symm).2]
    have hii := hn i i
    rw [he i i, hdi] at hii
    rw [← h, hdi]
    apply nonneg_of_mul_nonneg_right _ hsi
    linarith only [hii]
  · exact chord_bound hb hn ht hs z d he a b ha hb' _ _
      (div_mul_cancel₀ _ ha.ne').symm (div_mul_cancel₀ _ hb'.ne').symm h

end HeineShephard.Planar
