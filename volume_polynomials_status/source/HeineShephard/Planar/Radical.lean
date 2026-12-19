module

public import HeineShephard.Planar.Gram
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Rank and the image of the mixed-area matrix

A positive entry gives a positive vector for the bilinear form. Any functional
annihilating the image must annihilate the width vector, since otherwise one
could correct the positive vector along the radical to kill the width without
changing its energy. The resulting energy is a negative sum of squares.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Module
namespace HeineShephard.Planar

variable {n k : ℕ} {B : Mat n}

def imageSpace (B : Mat n) : Submodule ℝ (Vec n) := Submodule.span ℝ (Set.range B.col)

theorem finrank_imageSpace (B : Mat n) : finrank ℝ (imageSpace B) = B.rank :=
  (Matrix.rank_eq_finrank_span_cols B).symm

theorem States.column (D : States B k) (j : Fin n) :
    B.col j = (D.c * D.m j) • D.m - ∑ u, (D.w u * D.z u j) • D.z u := by
  funext i
  simp only [Matrix.col_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have heq : 2 * B i j =
      (∑ u, D.w u * D.z u i) * D.m j + (∑ u, D.w u * D.z u j) * D.m i -
      2 * (∑ u, D.w u * D.z u j * D.z u i) := by
    rw [D.energy, sum_mul, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    unfold H
    ring
  rw [D.mean, D.mean] at heq
  linarith

abbrev Form (n : ℕ) := Vec n →ₗ[ℝ] ℝ

/-- Action of a linear form on every column. -/
def dualVec (B : Mat n) (f : Form n) : Vec n := fun j => f (B.col j)

theorem States.dualVec_eq (D : States B k) (f : Form n) :
    dualVec B f = (D.c * f D.m) • D.m - ∑ u, (D.w u * f (D.z u)) • D.z u := by
  funext j
  unfold dualVec
  rw [D.column]
  simp only [map_sub, map_smul, map_sum, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  congr 1
  · ring
  · apply sum_congr rfl
    intro u _
    ring

theorem States.pairing (D : States B k) (f g : Form n) :
    g (dualVec B f) =
      D.c * f D.m * g D.m - ∑ u, D.w u * f (D.z u) * g (D.z u) := by
  rw [D.dualVec_eq]
  simp only [map_sub, map_smul, map_sum, smul_eq_mul]

theorem States.pairing_comm (D : States B k) (f g : Form n) :
    g (dualVec B f) = f (dualVec B g) := by
  rw [D.pairing, D.pairing]
  congr 1
  · ring
  · apply sum_congr rfl
    intro u _
    ring

theorem States.exists_positive_form (D : States B k) (hne : B ≠ 0) :
    ∃ g : Form n, 0 < g (dualVec B g) := by
  have hp : ∃ i j, 0 < B i j := by
    by_contra! h
    exact hne (Matrix.ext fun i j => le_antisymm (h i j) (D.entry_nonneg i j))
  obtain ⟨i,j,hij⟩ := hp
  refine ⟨(LinearMap.proj i : Form n) + (LinearMap.proj j : Form n), ?_⟩
  simp only [LinearMap.add_apply, LinearMap.proj_apply, dualVec, Matrix.col_apply]
  linarith [D.entry_nonneg i i, D.entry_nonneg j i, D.entry_nonneg j j]

theorem dualVec_zero {f : Form n} (hf : imageSpace B ≤ LinearMap.ker f) :
    dualVec B f = 0 := by
  funext j
  exact hf (Submodule.subset_span (Set.mem_range_self j))

theorem States.width_mem (D : States B k) (hne : B ≠ 0) : D.m ∈ imageSpace B := by
  by_contra hm
  obtain ⟨f, hf, hfker⟩ := Submodule.exists_le_ker_of_notMem hm
  obtain ⟨g, hg⟩ := D.exists_positive_form hne
  let p := g - (g D.m / f D.m) • f
  have hp : p D.m = 0 := by simp [p, hf]
  have hz := dualVec_zero hfker
  have hswap : f (dualVec B g) = 0 := by rw [D.pairing_comm, hz, map_zero]
  have hpg : dualVec B p = dualVec B g := by
    funext i
    have he := congrFun hz i
    simp only [dualVec, Pi.zero_apply] at he
    simp [dualVec, p, he]
  have hpos : 0 < p (dualVec B p) := by
    rw [hpg]
    simpa [p, hswap] using hg
  rw [D.pairing, hp, mul_zero, zero_sub, neg_pos] at hpos
  refine (not_lt_of_ge (sum_nonneg fun u _ => ?_)) hpos
  rw [mul_assoc]
  exact mul_nonneg (D.pos u).le (mul_self_nonneg _)

theorem States.state_mem (D : States B k) (hne : B ≠ 0) (u : Fin k) :
    D.z u ∈ imageSpace B := by
  by_contra hu
  obtain ⟨f, hf, hfker⟩ := Submodule.exists_le_ker_of_notMem hu
  have hm : f D.m = 0 := hfker (D.width_mem hne)
  have hpair := D.pairing f f
  rw [dualVec_zero hfker, map_zero, hm, mul_zero, zero_sub,
    eq_neg_iff_add_eq_zero, zero_add] at hpair
  have hsum : 0 < ∑ v, D.w v * f (D.z v) * f (D.z v) := by
    apply sum_pos'
    · intro v _
      rw [mul_assoc]
      exact mul_nonneg (D.pos v).le (mul_self_nonneg _)
    · refine ⟨u, mem_univ _, ?_⟩
      rw [mul_assoc, ← pow_two]
      exact mul_pos (D.pos u) (sq_pos_of_ne_zero hf)
  exact hsum.ne' hpair

end HeineShephard.Planar
