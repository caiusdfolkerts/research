module

public import HeineShephard.Curvature.Evaluation
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The principal minor test

The finite generators for the semidefinite conditions of (4.7) are all
principal minors. For the converse, a negative eigenvalue would give a
positive root of the monic polynomial det(XI + A), whose coefficients
are nonnegative sums of principal minors.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open Matrix
open scoped Matrix

variable {d : ℕ} {A S : Type} [CommRing A] [CommRing S]

def principalMinor (M : Matrix (Fin d) (Fin d) A) (s : Finset (Fin d)) : A :=
  (M.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det

theorem map_principalMinor (φ : A →+* S) (M : Matrix (Fin d) (Fin d) A) (s : Finset (Fin d)) :
    φ (principalMinor M s) = principalMinor (φ.mapMatrix M) s := by
  unfold principalMinor
  rw [RingHom.map_det]
  rfl

theorem transpose_radial : (radial d A)ᵀ = radial d A := by
  apply Matrix.ext
  intro i j
  exact mul_comm (MvPolynomial.X j : MvPolynomial (Fin d) A) (MvPolynomial.X i)

theorem transpose_hessian (p : MvPolynomial (Fin d) A) :
    (hessian p)ᵀ = hessian p := by
  apply Matrix.ext
  intro i j
  exact MvPolynomial.pderiv_comm j i p

theorem transpose_curvature (p : MvPolynomial (Fin d) A) :
    (curvature p)ᵀ = curvature p := by
  simp only [curvature, transpose_add, transpose_mul, transpose_sub, transpose_one,
    transpose_radial, transpose_hessian, transpose_smul, Matrix.mul_assoc]

theorem curvatureAt_isHermitian (p : MvPolynomial (Fin d) ℝ) (u : Fin d → ℝ) :
    (curvatureAt p u).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, curvatureAt, RingHom.mapMatrix_apply,
    ← Matrix.transpose_map, transpose_curvature]

private theorem neg_charpoly_coeff_nonneg (M : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ s, 0 ≤ principalMinor M s) {j : ℕ}
    (hj : j ≤ (-M).charpoly.natDegree) : 0 ≤ (-M).charpoly.coeff j := by
  rw [Matrix.charpoly_natDegree_eq_dim] at hj
  let k := Fintype.card (Fin d) - j
  have hkj : Fintype.card (Fin d) - k = j := Nat.sub_sub_self hj
  have he := Matrix.charpoly_coeff_eq_sum_minors (-M) k (Nat.sub_le _ _)
  rw [hkj] at he
  rw [he, Finset.mul_sum]
  apply Finset.sum_nonneg
  intro s hs
  simp only [Matrix.submatrix_neg, Pi.neg_apply, Matrix.det_neg, Fintype.card_coe,
    (Finset.mem_powersetCard.mp hs).2, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul,
    one_pow]
  exact h s

private theorem neg_charpoly_pos (M : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ s, 0 ≤ principalMinor M s) {x : ℝ} (hx : 0 < x) :
    0 < (-M).charpoly.eval x := by
  rw [Polynomial.eval_eq_sum_range]
  apply Finset.sum_pos'
  · intro j hj
    exact mul_nonneg (neg_charpoly_coeff_nonneg M h
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (pow_nonneg hx.le _)
  · refine ⟨(-M).charpoly.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
    rw [(-M).charpoly_monic.coeff_natDegree, one_mul]
    exact pow_pos hx _

theorem posSemidef_iff_principalMinor {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    M.PosSemidef ↔ ∀ s, 0 ≤ principalMinor M s := by
  constructor
  · intro h s
    exact (h.submatrix (Subtype.val : s → Fin d)).det_nonneg
  intro h
  rw [hM.posSemidef_iff_eigenvalues_nonneg]
  intro i
  change 0 ≤ hM.eigenvalues i
  by_contra! hneg
  have hev : M.charpoly.eval (hM.eigenvalues i) = 0 := by
    rw [hM.charpoly_eq, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  have hn := neg_charpoly_pos M h (neg_pos.mpr hneg)
  rw [Matrix.eval_charpoly] at hev hn
  rw [map_neg, neg_sub_neg, ← neg_sub, Matrix.det_neg, hev, mul_zero] at hn
  exact hn.false

theorem curvatureAt_psd_iff (p : MvPolynomial (Fin d) ℝ) (u : Fin d → ℝ) :
    (curvatureAt p u).PosSemidef ↔ ∀ s, 0 ≤ principalMinor (curvatureAt p u) s :=
  posSemidef_iff_principalMinor (curvatureAt_isHermitian p u)

end HeineShephard.Curvature
