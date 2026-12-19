module

public import HeineShephard.Planar.Heine

/-! # The three-body determinant and pairwise inequalities -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
namespace HeineShephard.Planar

variable {n : ℕ} {B : Mat n}

theorem eigen_sum (h : B.IsHermitian) : (∑ i, h.eigenvalues i) = ∑ i, B i i := by
  simpa [trace] using h.trace_eq_sum_eigenvalues.symm

theorem eigen_prod (h : B.IsHermitian) : (∏ i, h.eigenvalues i) = B.det := by
  simpa using h.det_eq_prod_eigenvalues.symm

theorem eigen_sum_nonneg (h : B.IsHermitian) (hn : Nonnegative B) :
    0 ≤ ∑ i, h.eigenvalues i := by
  rw [eigen_sum]
  exact sum_nonneg fun i _ => hn _ _

theorem AtMostOnePositive.others (h : AtMostOnePositive B) (hb : B.IsHermitian)
    {i j : Fin n} (hi : 0 < hb.eigenvalues i) (hij : i ≠ j) :
    hb.eigenvalues j ≤ 0 := by
  obtain ⟨_, he⟩ := h
  exact le_of_not_gt fun hj => hij (card_le_one.mp he i (mem_filter.mpr ⟨mem_univ _, hi⟩)
    j (mem_filter.mpr ⟨mem_univ _, hj⟩))

variable {A : Mat 3}

theorem AtMostOnePositive.det3 (h : AtMostOnePositive A) (hn : Nonnegative A) :
    0 ≤ A.det := by
  have hb := h.choose
  have ht := eigen_sum_nonneg hb hn
  rw [← eigen_prod hb, Fin.prod_univ_three]
  rw [Fin.sum_univ_three] at ht
  rcases le_or_gt (hb.eigenvalues 0) 0 with h0 | h0
  · rcases le_or_gt (hb.eigenvalues 1) 0 with h1 | h1
    · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h0 h1) (by linarith)
    · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h0 h1.le)
        (h.others hb h1 (by decide))
  · exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos h0.le (h.others hb h0 (by decide)))
      (h.others hb h0 (by decide))

theorem eigen_pairs3 (hb : A.IsSymm) (h : A.IsHermitian) :
    h.eigenvalues 0 * h.eigenvalues 1 + h.eigenvalues 0 * h.eigenvalues 2 +
      h.eigenvalues 1 * h.eigenvalues 2 =
      (A 0 0 * A 1 1 - A 0 1 ^ 2) + (A 0 0 * A 2 2 - A 0 2 ^ 2) +
        (A 1 1 * A 2 2 - A 1 2 ^ 2) := by
  have ht := eigen_sum h
  have hd := eigen_prod h
  have he := Matrix.eval_charpoly A 1
  rw [h.charpoly_eq, Fin.prod_univ_three] at he
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at ht
  rw [Fin.prod_univ_three, Matrix.det_fin_three] at hd
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    RCLike.ofReal_real_eq_id, id_eq, map_one, Matrix.det_fin_three,
    Matrix.sub_apply, Matrix.one_apply] at he
  norm_num [symm_entry hb 1 0, symm_entry hb 2 0, symm_entry hb 2 1] at he hd
  linarith only [he, hd, ht]

private theorem pair_not_both_positive {a b c : ℝ} (hp : 0 ≤ a*b*c)
    (hs : a*b + a*c + b*c ≤ 0) (ha : 0 < a) (hb : 0 < b) : False := by
  have hc := nonneg_of_mul_nonneg_right hp (mul_pos ha hb)
  linarith [mul_pos ha hb, mul_nonneg ha.le hc, mul_nonneg hb.le hc]

theorem signature_three (hb : A.IsSymm) (hn : Nonnegative A) :
    AtMostOnePositive A ↔ (∀ i j, i < j → A i i * A j j ≤ A i j ^ 2) ∧ 0 ≤ A.det := by
  constructor
  · intro h
    exact ⟨fun i j _ => ((indexOne_iff hb).mpr h).minor hb hn i j, h.det3 hn⟩
  · rintro ⟨hminor, hd⟩
    let h := Matrix.isHermitian_iff_isSymm.mpr hb
    have hsum := eigen_pairs3 hb h
    have hs : h.eigenvalues 0 * h.eigenvalues 1 + h.eigenvalues 0 * h.eigenvalues 2 +
        h.eigenvalues 1 * h.eigenvalues 2 ≤ 0 := by
      rw [hsum]
      linarith [hminor 0 1 (by decide), hminor 1 2 (by decide), hminor 0 2 (by decide)]
    rw [← eigen_prod h, Fin.prod_univ_three] at hd
    have h01 := pair_not_both_positive hd hs
    have h02 : 0 < h.eigenvalues 0 → 0 < h.eigenvalues 2 → False :=
      pair_not_both_positive (c := h.eigenvalues 1) (by linarith) (by linarith)
    have h12 : 0 < h.eigenvalues 1 → 0 < h.eigenvalues 2 → False :=
      pair_not_both_positive (c := h.eigenvalues 0) (by linarith) (by linarith)
    refine ⟨h, card_le_one.mpr ?_⟩
    intro i hi j hj
    have hp := (mem_filter.mp hi).2
    have hq := (mem_filter.mp hj).2
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h01 hp hq).elim
    · exact (h02 hp hq).elim
    · exact (h01 hq hp).elim
    · rfl
    · exact (h12 hp hq).elim
    · exact (h02 hq hp).elim
    · exact (h12 hq hp).elim
    · rfl

/-- The second characterization of Proposition 3.4, including vanishing
diagonals and singular matrices. -/
theorem heine_three (hb : A.IsSymm) (hn : Nonnegative A) :
    IsMixedArea A ↔ (∀ i j, i < j → A i i * A j j ≤ A i j ^ 2) ∧ 0 ≤ A.det :=
  (heine le_rfl hb hn).trans (signature_three hb hn)

end HeineShephard.Planar
