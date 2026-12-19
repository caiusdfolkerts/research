module

public import HeineShephard.Planar.Combinations

/-! # Heine's theorem for at most three bodies

We reduce the timelike columns one at a time by subtracting a multiple
of another column until the first null ray. Reversing the operation is
a nonnegative combination of bodies. With at most three columns the
remaining null pairing is realized by explicit segments.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
namespace HeineShephard.Planar

variable {n : ℕ} {B : Mat n}

theorem Nonnegative.positive_entry (h : Nonnegative B) (hne : B ≠ 0) :
    ∃ i j, 0 < B i j := by
  by_contra! he
  exact hne (Matrix.ext fun i j => le_antisymm (he i j) (h i j))

theorem hollow_small (hb : B.IsSymm) (hn : Nonnegative B) (hz : ∀ i, B i i = 0)
    (hs : n ≤ 3) : Realized B := by
  by_cases h0 : B = 0
  · rw [h0]
    exact realized_zero _
  obtain ⟨i, j, hp⟩ := hn.positive_entry h0
  have hij : i ≠ j := by rintro rfl; rw [hz] at hp; exact lt_irrefl _ hp
  apply Realized.determinants hb hn hz i j hp
  intro k l hki hkj hli hlj hkl
  omega

theorem isolated (h : IndexOne B) (hb : B.IsSymm) (hn : Nonnegative B)
    (i : Fin n) (hi : 0 < B i i) (hz : ∀ j, j ≠ i → B i j = 0) : Realized B := by
  have he (k l : Fin n) (hk : k ≠ i) : B k l = 0 := by
    have hp : 0 < B.toBilin'Aux (unitVec i) (unitVec i) := by rwa [pairing_unitVec]
    have hor : B.toBilin'Aux (unitVec i) (unitVec k) = 0 := by
      rw [pairing_unitVec, hz k hk]
    simpa only [pairing_unitVec] using h.radical hb hp (hn.units i k).1 hor (unitVec l)
  apply Realized.product (fun k => B i k) (fun k => if k = i then 1/2 else 0) (hn i)
  · intro k
    split <;> norm_num
  · intro k l
    by_cases hk : k = i <;> by_cases hl : l = i
    · rw [hk, hl]
      simp
      ring
    · simp [hk, hl, hz l hl]
    · simp [hk, he k l hk, hz k hk]
    · simp [hk, hl, he k l hk]

def positiveDiag (B : Mat n) : Finset (Fin n) := univ.filter fun i => 0 < B i i

theorem unitVec_nonneg (i j : Fin n) : 0 ≤ unitVec i j := by
  by_cases h : j = i <;> simp [unitVec, h]

/-- A single reduction, valid in any dimension. -/
theorem reduce_diagonal (h : IndexOne B) (hb : B.IsSymm) (hn : Nonnegative B)
    (i j : Fin n) (hji : j ≠ i) (hi : 0 < B i i) (hij : 0 < B i j) :
    ∃ C : Mat n, IndexOne C ∧ C.IsSymm ∧ Nonnegative C ∧
      positiveDiag C ⊂ positiveDiag B ∧ (Realized C → Realized B) := by
  obtain ⟨a, ha, hz, hpos⟩ := h.null_step hb hn i j hi hij
  let r (k : Fin n) := if k = i then a else 0
  let V (k : Fin n) := unitVec k - r k • unitVec j
  let C := gram B V
  have hc : C.IsSymm := gram_symm hb _
  have he (k l) (hk : k ≠ i) (hl : l ≠ i) : C k l = B k l := by
    simp only [C, gram_apply, V, r, ite_eq_right hk, ite_eq_right hl, zero_smul, sub_zero,
      pairing_unitVec]
  have hci : C i i = 0 := by simpa only [C, gram_apply, V, r, ↓reduceIte] using hz
  have hic (k : Fin n) : 0 ≤ C i k := by
    by_cases hk : k = i
    · rw [hk, hci]
    · simpa only [C, gram_apply, V, r, ↓reduceIte, ite_eq_right hk, zero_smul, sub_zero]
        using hpos k
  refine ⟨C, h.pullback _, hc, ?_, ?_, ?_⟩
  · intro k l
    by_cases hk : k = i
    · rw [hk]
      exact hic _
    by_cases hl : l = i
    · rw [hl, symm_entry hc]
      exact hic _
    rw [he k l hk hl]
    exact hn _ _
  · constructor
    · intro k hk
      have hp := (mem_filter.mp hk).2
      have hki : k ≠ i := by rintro rfl; rw [hci] at hp; exact lt_irrefl _ hp
      exact mem_filter.mpr ⟨mem_univ _, he k k hki hki ▸ hp⟩
    · intro hs
      have hp := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ i, hi⟩))).2
      exact (lt_irrefl _) (hci ▸ hp)
  · intro hr
    apply hr.of_gram (fun k => unitVec k + r k • unitVec j)
    · intro k l
      exact add_nonneg (unitVec_nonneg _ _) (mul_nonneg
        (show 0 ≤ r k by unfold r; split; exact ha.le; exact le_rfl) (unitVec_nonneg _ _))
    · intro k l
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        pairing_unitVec, C, gram_apply, V, show r j = 0 by simp [r, hji], zero_smul, sub_zero,
        map_sub, LinearMap.sub_apply]
      ring

theorem heine_realize (hs : n ≤ 3) (hb : B.IsSymm) (hn : Nonnegative B)
    (h : IndexOne B) : Realized B := by
  classical
  generalize hd : (positiveDiag B).card = d
  induction d using Nat.strong_induction_on generalizing B with
  | ind d ih =>
    by_cases hz : ∀ i, B i i = 0
    · exact hollow_small hb hn hz hs
    obtain ⟨i, hi⟩ := not_forall.mp hz
    have hip := lt_of_le_of_ne (hn i i) (Ne.symm hi)
    by_cases he : ∃ j, j ≠ i ∧ 0 < B i j
    · obtain ⟨j, hji, hij⟩ := he
      obtain ⟨C, hc, hcs, hcn, hlt, hr⟩ := reduce_diagonal h hb hn i j hji hip hij
      exact hr (ih _ ((card_lt_card hlt).trans_eq hd) hcs hcn hc rfl)
    · exact isolated h hb hn i hip fun j hj =>
        le_antisymm (not_lt.mp fun hij => he ⟨j, hj, hij⟩) (hn i j)

/-- Proposition 3.4, first equivalence. -/
theorem heine (hs : n ≤ 3) (hb : B.IsSymm) (hn : Nonnegative B) :
    IsMixedArea B ↔ AtMostOnePositive B := by
  constructor
  · intro h
    by_cases hpos : 0 < n
    · exact h.one_positive hb hpos
    · have hz : n = 0 := by omega
      subst n
      exact ⟨isHermitian_iff_isSymm.mpr hb, by simp⟩
  · intro h
    exact (heine_realize hs hb hn ((indexOne_iff hb).mpr h)).isMixed

end HeineShephard.Planar
