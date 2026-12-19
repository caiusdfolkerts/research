module

public import HeineShephard.Planar.Refinement

/-! # The Plücker inequalities for four planar bodies

This proves the necessary inequalities of Averkov and Soprunov, *Plücker-type
inequalities for mixed areas and intersection numbers of curve arrangements*,
arXiv:2112.13128, reference [4] of the paper. After the segment case, the
proof uses a simultaneous reduction to the first six directions and the
interlacing of both pairs of triples. This avoids a classification of the
possible arrangements of the normals.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace HeineShephard.Planar

namespace Plucker

variable {A B C D : PlanarBody} {e f g z : Three}

theorem det_smul_left (u v : Point) (r : ℝ) :
    determinant (r • u) v = r * determinant u v := by
  rw [det_swap v _, det_smul, det_swap u v]
  ring

theorem Triple.reindex (h : Triple e) (f : Equiv.Perm (Fin 3)) :
    Triple (e ∘ f) :=
  ⟨(Equiv.sum_comp f e).trans h.balanced, fun _ _ hne => h.indep _ _ (f.injective.ne hne)⟩

theorem Triple.unique_weights (he : Triple e) (hg : Triple g)
    (r : Fin 3 → ℝ) (hp : ∀ i, 0 < r i) (hr : ∀ i, g i = r i • e i)
    (i j : Fin 3) : r i = r j := by
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨k, hki, hkj⟩ := Plucker.third hij
  have hd := hg.det_third hki (Ne.symm hkj) (Ne.symm hij)
  rw [hr k, hr j, hr i, det_smul_left, det_smul_left, det_smul, det_smul,
    he.det_third hki (Ne.symm hkj) (Ne.symm hij)] at hd
  apply mul_left_cancel₀ (hp k).ne'
  apply mul_right_cancel₀ (he.indep _ _ hki)
  linarith only [hd]

theorem proportional (ha : Represents A e) (hc : Represents C g)
    (he : Triple e) (hg : Triple g) (h : ∀ i, ∃ j, Along (e j) (g i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ T, M T C = r * M T A := by
  choose j hj using h
  have hj' : Function.Injective j := by
    intro a b hab
    apply of_not_not
    intro hne
    apply hg.distinct hne
    exact (hj a).symm.trans (by rw [hab]; exact hj b)
  let f := Equiv.ofBijective j ⟨hj', Finite.surjective_of_injective hj'⟩
  unfold Along at hj
  choose r hp hr using hj
  have eqn := (he.reindex f).unique_weights hg r hp hr
  refine ⟨r 0,hp 0,fun T => ?_⟩
  rw [M_rep hc, M_rep ha, ← Equiv.sum_comp f (fun i => edgeSupport T (e i)), mul_sum]
  apply sum_congr rfl
  intro i _
  rw [hr, edgeSupport_smul T _ (hp i).le, eqn i 0]
  rfl

theorem Bad.not_proportional (h : Bad A B C D) (r : ℝ) (he : ∀ T, M T C = r * M T A) :
    False := by
  unfold Bad at h
  rw [he B, M_comm B A, M_comm C D, he D, M_comm D A] at h
  linarith only [h, mul_nonneg (M_nonneg A C) (M_nonneg B D)]

theorem polygon_inequality (ha : Polygon A) (hb : Polygon B) (hc : Polygon C) (hd : Polygon D) :
    M A B * M C D ≤ M A C * M B D + M A D * M B C := by
  apply le_of_not_gt
  intro h
  obtain ⟨A',B',C',D',e,f,g,z,he,hf,hg,hz,h',hi,hj,hg',hz'⟩ :=
    Bad.reduced h ha hb hc hd
  rcases hi.pure hj hg' hz' with hu | hu
  · obtain ⟨r, _, heq⟩ := proportional he hg hi.left hj.left hu
    exact h'.not_proportional r heq
  · obtain ⟨r, _, heq⟩ := proportional hf hg hi.right hj.left hu
    exact h'.swap.not_proportional r heq

end Plucker

variable {n : ℕ} {B : Mat n}

/-- The indices are allowed to coincide. -/
theorem OrderedGram.plucker (h : OrderedGram B) (i j k l : Fin n) :
    B i j * B k l ≤ B i k * B j l + B i l * B j k := by
  obtain ⟨_, _, _, ⟨P⟩⟩ := h.boundary
  obtain ⟨K, hK, rfl⟩ := P.realize
  have hp (i : Fin n) := Plucker.Polygon.of_rep (hK i)
  have he := Plucker.polygon_inequality (hp i) (hp j) (hp k) (hp l)
  simp only [Plucker.M, mixedMatrix_apply] at he ⊢
  linarith only [he]

theorem Realized.plucker (h : Realized B) (i j k l : Fin n) :
    B i j * B k l ≤ B i k * B j l + B i l * B j k := by
  obtain ⟨K, rfl⟩ := h
  exact (mixedMatrix_gram K (lt_of_le_of_lt (Nat.zero_le _) i.isLt)).plucker i j k l

def X (A : Mat 4) := A 0 1 * A 2 3
def Y (A : Mat 4) := A 0 2 * A 1 3
def Z (A : Mat 4) := A 0 3 * A 1 2

def Triangle (A : Mat 4) : Prop :=
  X A ≤ Y A + Z A ∧ Y A ≤ X A + Z A ∧ Z A ≤ X A + Y A

def TriangleEquality (A : Mat 4) : Prop :=
  X A = Y A + Z A ∨ Y A = X A + Z A ∨ Z A = X A + Y A

theorem Realized.triangle {A : Mat 4} (h : Realized A) : Triangle A := by
  refine ⟨h.plucker 0 1 2 3, ?_, ?_⟩
  · simpa only [X,Y,Z,symm_entry h.symm 2 1] using h.plucker 0 2 1 3
  · simpa only [X,Y,Z,symm_entry h.symm 3 2,symm_entry h.symm 3 1] using h.plucker 0 3 1 2

end HeineShephard.Planar
