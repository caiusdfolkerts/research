module
public import Rigidity.ImageFaces
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Framework
open Matrix Module Set
variable {d : ℕ} {V F : Type*} (P Q : Framework d V F) {g : HomMatrix d}

def liftDirection (d : ℕ) : Space d →ₗ[ℝ] (Fin (d+1) → ℝ) where
  toFun x := Fin.snoc (fun k => x k) 0
  map_add' := by
    intro x y
    ext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
  map_smul' := by
    intro r x
    ext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp

def subtractBase (x : Space d) : (Fin (d+1) → ℝ) →ₗ[ℝ] Space d where
  toFun w := spatialPart w - w (Fin.last d) • x
  map_add' := by intros; ext; simp [spatialPart]; ring
  map_smul' := by intros; ext; simp [spatialPart]; ring

theorem dimension_le_of_lifts (c : V → ℝ) (hc : ∀ i, c i ≠ 0)
    (lift : ∀ i, g *ᵥ P.homogeneous i = c i • Q.homogeneous i)
    (S : Set V) (ne : S.Nonempty) :
    finrank ℝ (vectorSpan ℝ (Q.p '' S)) ≤ finrank ℝ (vectorSpan ℝ (P.p '' S)) := by
  obtain ⟨i,hi⟩ := ne
  let L := (subtractBase (Q.p i)).comp (g.mulVecLin.comp (liftDirection d))
  have proj (j : V) : subtractBase (Q.p i) (Q.homogeneous j) = Q.p j - Q.p i := by
    ext; simp [subtractBase, homogeneous, spatialPart]
  have eq (j : V) : L (P.p j - P.p i) = c j • (Q.p j - Q.p i) := by
    have diff : liftDirection d (P.p j - P.p i) = P.homogeneous j - P.homogeneous i := by
      ext k
      refine Fin.lastCases ?_ (fun r => ?_) k <;> simp [liftDirection, homogeneous]
    simp only [L, LinearMap.comp_apply, diff, mulVecLin_apply, mulVec_sub, lift]
    simp only [
      map_sub, map_smul, proj, sub_self, smul_zero, sub_zero]
  apply le_trans _ (Submodule.finrank_map_le L (vectorSpan ℝ (P.p '' S)))
  apply Submodule.finrank_mono
  rw [vectorSpan_eq_span_vsub_set_right ℝ (mem_image_of_mem Q.p hi), Submodule.span_le]
  rintro _ ⟨_,⟨j,hj,rfl⟩,rfl⟩
  have h : P.p j - P.p i ∈ vectorSpan ℝ (P.p '' S) :=
    vsub_mem_vectorSpan ℝ (mem_image_of_mem P.p hj) (mem_image_of_mem P.p hi)
  refine ⟨(c j)⁻¹ • (P.p j - P.p i), Submodule.smul_mem _ _ h, ?_⟩
  rw [map_smul, eq, inv_smul_smul₀ (hc j)]
  rfl

theorem image_dimension (hg : P.Admissible g) (S : Set V) (ne : S.Nonempty) :
    finrank ℝ (vectorSpan ℝ ((P.projectiveImage g).p '' S)) =
      finrank ℝ (vectorSpan ℝ (P.p '' S)) := by
  apply le_antisymm (P.dimension_le_of_lifts _ _ (fun j => (hg.2 j).ne') (P.image_lift hg) S ne)
  apply (P.projectiveImage g).dimension_le_of_lifts P (g := g⁻¹)
    (fun j => (P.denominator g j)⁻¹) (fun j => inv_ne_zero (hg.2 j).ne') _ S ne
  intro j
  apply (eq_inv_smul_iff₀ (hg.2 j).ne').mpr
  rw [← Matrix.mulVec_smul, ← P.image_lift hg, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.1), Matrix.one_mulVec]

end ProjectiveRigidity.Framework
