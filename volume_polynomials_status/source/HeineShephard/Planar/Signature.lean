module

public import HeineShephard.Planar.MixedArea
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

/-! # The signature of a mixed-area matrix -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
namespace HeineShephard.Planar

variable {n : ℕ} {B : Mat n}

/-- Literal signature condition, counting eigenvalues with multiplicities. -/
def AtMostOnePositive (B : Mat n) : Prop :=
  ∃ h : B.IsHermitian, (univ.filter fun i => 0 < h.eigenvalues i).card ≤ 1

/-- An equivalent formulation convenient for restriction and limits. -/
def IndexOne (B : Mat n) : Prop :=
  ∃ f : Vec n →ₗ[ℝ] ℝ, ∀ x, f x = 0 → B.toBilin'Aux x x ≤ 0

/-- Entrywise nonnegativity. -/
def Nonnegative (B : Mat n) : Prop := ∀ i j, 0 ≤ B i j

def unitVec (i : Fin n) : Vec n := Pi.single i 1

theorem pairing_unitVec (i j : Fin n) :
    B.toBilin'Aux (unitVec i) (unitVec j) = B i j :=
  Matrix.toBilin'Aux_single _ _ _

theorem pairing_dot (B : Mat n) (x y : Vec n) :
    B.toBilin'Aux x y = x ⬝ᵥ B *ᵥ y := Matrix.toBilin'_apply' B x y

theorem pairing_sum (B : Mat n) (x y : Vec n) :
    B.toBilin'Aux x y = ∑ i, ∑ j, x i * B i j * y j := Matrix.toBilin'_apply B x y

theorem symm_entry (hB : B.IsSymm) (i j : Fin n) : B i j = B j i :=
  congrFun (congrFun hB j) i

theorem pairing_symm (hB : B.IsSymm) (x y : Vec n) :
    B.toBilin'Aux x y = B.toBilin'Aux y x := by
  rw [pairing_dot, pairing_dot, dotProduct_mulVec x, ← mulVec_transpose, hB,
    dotProduct_comm]

theorem pairing_congr {m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (x y : Vec m) :
    (Aᵀ * B * A).toBilin'Aux x y = B.toBilin'Aux (A *ᵥ x) (A *ᵥ y) := by
  rw [pairing_dot, pairing_dot, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x,
    vecMul_transpose]

theorem IndexOne.congr (h : IndexOne B) {m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    IndexOne (Aᵀ * B * A) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.comp A.mulVecLin, fun x hx => ?_⟩
  rw [pairing_congr]
  exact hf _ hx

theorem IndexOne.of_le {C : Mat n} (h : IndexOne B)
    (hc : ∀ x, C.toBilin'Aux x x ≤ B.toBilin'Aux x x) : IndexOne C := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun x hx => (hc x).trans (hf x hx)⟩

theorem IndexOne.orth (h : IndexOne B) (hB : B.IsSymm) {x y : Vec n}
    (hx : 0 < B.toBilin'Aux x x) (hxy : B.toBilin'Aux x y = 0) :
    B.toBilin'Aux y y ≤ 0 := by
  obtain ⟨f, hf⟩ := h
  have hp : 0 < f x ^ 2 := sq_pos_of_ne_zero fun he => (hx.not_ge (hf x he))
  have hq := hf (f x • y - f y • x) (by simp [mul_comm])
  have hyx : B.toBilin'Aux y x = 0 := (pairing_symm hB _ _).trans hxy
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hxy, hyx] at hq
  apply nonpos_of_mul_nonpos_right _ hp
  nlinarith only [hq, mul_nonneg (sq_nonneg (f y)) hx.le]

theorem IndexOne.cauchy (h : IndexOne B) (hB : B.IsSymm) {x : Vec n}
    (hx : 0 < B.toBilin'Aux x x) (y : Vec n) :
    B.toBilin'Aux x x * B.toBilin'Aux y y ≤ B.toBilin'Aux x y ^ 2 := by
  have hq := h.orth hB (y := (B.toBilin'Aux x x) • y - (B.toBilin'Aux x y) • x) hx
    (by simp [mul_comm])
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    pairing_symm hB y x] at hq
  apply le_of_mul_le_mul_left _ hx
  nlinarith only [hq]

theorem IndexOne.minor (h : IndexOne B) (hB : B.IsSymm) (hn : Nonnegative B)
    (i j : Fin n) : B i i * B j j ≤ B i j ^ 2 := by
  rcases (hn i i).eq_or_lt with hv | hv
  · rw [← hv, zero_mul]
    exact sq_nonneg _
  · have hi : 0 < B.toBilin'Aux (unitVec i) (unitVec i) := by rwa [pairing_unitVec]
    simpa only [pairing_unitVec] using h.cauchy hB hi (unitVec j)

theorem IndexOne.diagonal (d : Vec n) :
    IndexOne (Matrix.diagonal d) ↔ (univ.filter fun i => 0 < d i).card ≤ 1 := by
  constructor
  · intro h
    apply card_le_one.mpr
    intro i hi j hj
    have hd : (Matrix.diagonal d).IsSymm := by simp [Matrix.IsSymm]
    have hp : 0 < (Matrix.diagonal d).toBilin'Aux (unitVec i) (unitVec i) := by
      simpa only [pairing_unitVec, diagonal_apply_eq] using (mem_filter.mp hi).2
    by_contra he
    have hz : (Matrix.diagonal d).toBilin'Aux (unitVec i) (unitVec j) = 0 := by
      rw [pairing_unitVec, diagonal_apply_ne _ he]
    have hh := h.orth hd hp hz
    rw [pairing_unitVec, diagonal_apply_eq] at hh
    exact (mem_filter.mp hj).2.not_ge hh
  · intro h
    have hg (x : Vec n) (hx : ∀ i, 0 < d i → x i = 0) :
        (Matrix.diagonal d).toBilin'Aux x x ≤ 0 := by
      rw [pairing_dot, dotProduct]
      apply sum_nonpos
      intro i _
      rw [mulVec_diagonal, mul_left_comm, ← sq]
      rcases le_or_gt (d i) 0 with hi | hi
      · exact mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg _)
      · simp [hx i hi]
    by_cases he : ∃ i, 0 < d i
    · obtain ⟨i, hi⟩ := he
      refine ⟨LinearMap.proj i, fun x hx => hg x fun j hj => ?_⟩
      rw [card_le_one.mp h j (mem_filter.mpr ⟨mem_univ _, hj⟩)
        i (mem_filter.mpr ⟨mem_univ _, hi⟩)]
      exact hx
    · exact ⟨0, fun x _ => hg x fun i hi => False.elim (he ⟨i, hi⟩)⟩

theorem IndexOne.iff_eigenvalues (hB : B.IsHermitian) :
    IndexOne B ↔ (univ.filter fun i => 0 < hB.eigenvalues i).card ≤ 1 := by
  let U : Mat n := hB.eigenvectorUnitary
  have he : Uᵀ * B * U = Matrix.diagonal hB.eigenvalues := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U] using
      hB.conjStarAlgAut_star_eigenvectorUnitary
  have hf : U * Matrix.diagonal hB.eigenvalues * Uᵀ = B := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U] using
      hB.spectral_theorem.symm
  rw [← IndexOne.diagonal, ← he]
  refine ⟨fun h => h.congr _, fun h => ?_⟩
  have hc := h.congr Uᵀ
  rwa [transpose_transpose, he, hf] at hc

theorem indexOne_iff (hB : B.IsSymm) : IndexOne B ↔ AtMostOnePositive B := by
  constructor
  · intro h
    have hh := Matrix.isHermitian_iff_isSymm.mpr hB
    exact ⟨hh, (IndexOne.iff_eigenvalues hh).mp h⟩
  · rintro ⟨hh, h⟩
    exact (IndexOne.iff_eigenvalues hh).mpr h

end HeineShephard.Planar
