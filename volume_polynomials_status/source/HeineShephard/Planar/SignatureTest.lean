module

public import HeineShephard.Planar.Signature

/-! # Signature test on the positive orthant

A symmetric, entrywise nonnegative nonzero matrix is nonpositive on
the kernel of its row sum functional exactly when the centered matrix
in Proposition 3.5 is positive semidefinite.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
namespace HeineShephard.Planar

variable {n : ℕ} {B : Mat n}

def coeffForm (v : Vec n) : Form n where
  toFun x := v ⬝ᵥ x
  map_add' := dotProduct_add _
  map_smul' := fun _ _ => dotProduct_smul _ _ _

theorem coeffForm_dualVec (B : Mat n) (x y : Vec n) :
    coeffForm y (dualVec B (coeffForm x)) = B.toBilin'Aux x y := by
  rw [pairing_dot, dotProduct_mulVec, dotProduct_comm]
  rfl

theorem OrderedGram.nonnegative (h : OrderedGram B) : Nonnegative B := by
  obtain ⟨_, _, ⟨D⟩⟩ := h.states
  exact D.entry_nonneg

theorem OrderedGram.indexOne (h : OrderedGram B) : IndexOne B := by
  obtain ⟨_, _, ⟨D⟩⟩ := h.states
  refine ⟨coeffForm D.m, fun x hx => ?_⟩
  have hx' : coeffForm x D.m = 0 := (dotProduct_comm x D.m).trans hx
  rw [← coeffForm_dualVec, D.pairing, hx', mul_zero, zero_sub]
  apply neg_nonpos.mpr
  apply sum_nonneg
  intro u _
  rw [mul_assoc, ← sq]
  exact mul_nonneg (D.pos u).le (sq_nonneg _)

theorem IsMixedArea.one_positive (h : IsMixedArea B) (hB : B.IsSymm) (hn : 0 < n) :
    AtMostOnePositive B :=
  (indexOne_iff hB).mp (((ordered_gram_criterion hn hB).mp h).indexOne)

theorem Nonnegative.total_pos (h : Nonnegative B) (hne : B ≠ 0) :
    0 < B.toBilin'Aux 1 1 := by
  have hp : ∃ i j, 0 < B i j := by
    by_contra! he
    exact hne (Matrix.ext fun i j => le_antisymm (he i j) (h i j))
  obtain ⟨i, j, hij⟩ := hp
  simp only [pairing_sum, Pi.one_apply, one_mul, mul_one]
  exact sum_pos' (fun a _ => sum_nonneg fun b _ => h a b)
    ⟨i, mem_univ _, sum_pos' (fun b _ => h i b) ⟨j, mem_univ _, hij⟩⟩

def centered (B : Mat n) : Mat n :=
  vecMulVec (B *ᵥ 1) (B *ᵥ 1) - ((1 : Vec n) ⬝ᵥ B *ᵥ 1) • B

theorem centered_pairing (hB : B.IsSymm) (x y : Vec n) :
    (centered B).toBilin'Aux x y =
      B.toBilin'Aux 1 x * B.toBilin'Aux 1 y - B.toBilin'Aux 1 1 * B.toBilin'Aux x y := by
  rw [pairing_symm hB 1 x, pairing_symm hB 1 y]
  simp only [pairing_dot, centered, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    vecMulVec_mulVec, smul_eq_mul]
  change (x ⬝ᵥ B *ᵥ 1) * (B *ᵥ 1 ⬝ᵥ y) - _ = _
  rw [dotProduct_comm (B *ᵥ 1) y]

theorem centered_symm (hB : B.IsSymm) : (centered B).IsSymm := by
  ext i j
  simp only [transpose_apply, centered, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    symm_entry hB j i, mul_comm]

theorem signature_test (hB : B.IsSymm) (hn : Nonnegative B) (hne : B ≠ 0) :
    AtMostOnePositive B ↔ (centered B).PosSemidef := by
  rw [← indexOne_iff hB]
  have ht := hn.total_pos hne
  constructor
  · intro h
    apply PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (centered_symm hB))
    intro x
    rw [star_trivial, ← pairing_dot, centered_pairing hB, ← sq]
    exact sub_nonneg.mpr (h.cauchy hB ht x)
  · intro h
    refine ⟨B.toBilin'Aux 1, fun x hx => ?_⟩
    have hp := h.dotProduct_mulVec_nonneg x
    rw [star_trivial, ← pairing_dot, centered_pairing hB, hx, zero_mul, zero_sub] at hp
    exact nonpos_of_mul_nonpos_right (neg_nonneg.mp hp) ht

end HeineShephard.Planar
