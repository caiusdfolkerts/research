module

public import HeineShephard.Planar.HollowForms
public import HeineShephard.Planar.Products

/-! # The explicit three-direction realization in Heine's theorem -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset

namespace HeineShephard.Planar

variable {B : Mat 3}

theorem ThreeForms.index_one (hb : B.IsSymm) (hn : Nonnegative B)
    (h : IndexOne B) : ThreeForms B := by
  classical
  generalize hd : (positiveDiag B).card = d
  induction d using Nat.strong_induction_on generalizing B with
  | ind d ih =>
    by_cases ht : ∀ i, B i i = 0
    · exact ThreeForms.hollow hb hn ht
    obtain ⟨i,hi⟩ := not_forall.mp ht
    have hi' := lt_of_le_of_ne (hn i i) (Ne.symm hi)
    by_cases he : ∃ j, j ≠ i ∧ 0 < B i j
    · obtain ⟨j,hji,hij⟩ := he
      obtain ⟨a,ha,hz,hpos⟩ := h.null_step hb hn i j hi' hij
      let r (k : Fin 3) := if k = i then a else 0
      let V (k : Fin 3) := unitVec k - r k • unitVec j
      let C := gram B V
      have hc : C.IsSymm := gram_symm hb _
      have htt (k) (hk : k ≠ i) : V k = unitVec k := by simp [V,r,hk]
      have hci : C i i = 0 := by simpa only [C,gram_apply,V,r,↓reduceIte] using hz
      have hic (k) : 0 ≤ C i k := by
        by_cases hk : k = i
        · rw [hk,hci]
        rw [show C i k = B.toBilin'Aux (V i) (V k) by rfl,htt k hk]
        simpa only [V,r,↓reduceIte] using hpos k
      have hc' : Nonnegative C := by
        intro k l
        by_cases hk : k = i
        · rw [hk]; exact hic _
        by_cases hl : l = i
        · rw [hl,symm_entry hc]; exact hic _
        rw [show C k l = B.toBilin'Aux (V k) (V l) by rfl, htt k hk,htt l hl,pairing_unitVec]
        exact hn _ _
      have hlt : positiveDiag C ⊂ positiveDiag B := by
        constructor
        · intro k hk
          have hp := (mem_filter.mp hk).2
          have hki : k ≠ i := fun ht => by rw [ht,hci] at hp; exact lt_irrefl _ hp
          rw [show C k k = B.toBilin'Aux (V k) (V k) by rfl,htt k hki,pairing_unitVec] at hp
          exact mem_filter.mpr ⟨mem_univ _,hp⟩
        · intro hh
          have hp := (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ i,hi'⟩))).2
          exact (lt_irrefl _) (hci ▸ hp)
      have hr := ih _ ((card_lt_card hlt).trans_eq hd) hc hc' (h.pullback V) rfl
      apply hr.of_gram (fun k => unitVec k + r k • unitVec j)
      · intro k l
        exact add_nonneg (unitVec_nonneg _ _) (mul_nonneg
          (show 0 ≤ r k by unfold r; split; exact ha.le; exact le_rfl) (unitVec_nonneg _ _))
      · intro k l
        simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
          pairing_unitVec,C,gram_apply,V,show r j = 0 by simp [r,hji],zero_smul,sub_zero,
          map_sub,LinearMap.sub_apply]
        ring
    · exact ThreeForms.isolated h hb hn i hi' fun j hj =>
        le_antisymm (not_lt.mp fun hij => he ⟨j,hj,hij⟩) (hn i j)

variable {n : ℕ} {A : Mat n}

theorem three_forms (hs : n ≤ 3) (hb : A.IsSymm) (hn : Nonnegative A) (h : AtMostOnePositive A) :
    ThreeForms A := by
  by_cases hp : 0 < n
  · let φ (i : Fin 3) : Fin n := if hi : i.val < n then ⟨i.val,hi⟩ else ⟨0,hp⟩
    have hφ (i : Fin n) : φ (Fin.castLE hs i) = i := by simp [φ]
    have hf := ThreeForms.index_one (symm_reindex hb φ) (hn.reindex φ)
      (((indexOne_iff hb).mpr h).reindex φ)
    have hh := hf.reindex (Fin.castLE hs)
    have he : (A.submatrix φ φ).submatrix (Fin.castLE hs) (Fin.castLE hs) = A := by
      ext i j
      simp only [Matrix.submatrix_apply,hφ]
    rw [he] at hh
    exact hh
  · have hz : n = 0 := by omega
    subst n
    exact ⟨0,fun i => Fin.elim0 i,Matrix.ext fun i => Fin.elim0 i⟩

theorem heine_forms (hs : n ≤ 3) (hb : A.IsSymm) (hn : Nonnegative A) :
    IsMixedArea A ↔ ThreeForms A :=
  ⟨fun h => three_forms hs hb hn ((heine hs hb hn).mp h),fun h => h.realized.isMixed⟩

theorem heine_zonotope (hs : n ≤ 3) (hb : A.IsSymm) (hn : Nonnegative A) (h : IsMixedArea A) :
    ∃ V : Matrix (Fin n) (Fin 3) ℝ, (∀ i j, 0 ≤ V i j) ∧
      mixedMatrix (zonotope V) = A ∧ ∀ t, quad A t =
        linearCoeffs V 0 t * linearCoeffs V 1 t + linearCoeffs V 0 t * linearCoeffs V 2 t +
          linearCoeffs V 1 t * linearCoeffs V 2 t := by
  obtain ⟨V,hv,rfl⟩ := (heine_forms hs hb hn).mp h
  exact ⟨V,hv,zonotope_mixed hv,zonotope_quad V⟩

end HeineShephard.Planar
