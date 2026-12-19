module

public import HeineShephard.Planar.Code
public import VolumePolynomials.BalancedEdgeBody

/-! # Edge codes and genuine Lebesgue mixed areas

The ambient plane is ℝ × ℝ with product Lebesgue measure. We use the
first-variation representation from the earlier volume-polynomial
development. It is tested against **every** compact convex body and
constructed there from the facet formula, including the inverse construction
of a convex body from any finite family of balanced edge vectors.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset MeasureTheory
open VolumePolynomials VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarCorner VolumePolynomials.PlanarEdges
open scoped Pointwise
namespace HeineShephard.Planar

abbrev PlanarBody := ConvexBody Point
abbrev Tuple (n : ℕ) := Fin n → PlanarBody

variable {n s t : ℕ} {B : Mat n} {ι : Type*} [Fintype ι]

def mixedMatrix (K : Tuple n) : Mat n :=
  Matrix.of fun i j => mixedArea volume (K i) (K j)

theorem mixedMatrix_apply (K : Tuple n) (i j : Fin n) :
    mixedMatrix K i j = mixedArea volume (K i) (K j) := rfl

theorem mixedMatrix_symm (K : Tuple n) : (mixedMatrix K).IsSymm :=
  Matrix.ext fun _ _ => mixedArea_symm _ _ _

theorem represented_matrix {K : Tuple n} {e : Code n ι} (hr : ∀ i, Represents (K i) (e i)) :
    mixedMatrix K = edgeMatrix e := by
  ext i j
  have h := (hr i).mixedArea_identity (hr j)
  have hi := (hr i).total_variation
  have hj := (hr j).total_variation
  have hp : (∑ u, ∑ v, overlap (e i u) (e j v)) = cornerPairing (e i) (e j) := by
    simp only [cornerPairing, pairKernel_eq_min, overlap]
  rw [mixedMatrix_apply, edgeMatrix_apply, hi.1, hi.2, hj.1, hj.2, hp]
  linarith

private theorem equal_signed_parts (f : ι → ℝ) (hf : ∑ i, f i = 0) :
    (∑ i, max (-(f i)) 0) = ∑ i, max (f i) 0 := by
  have hid (i : ι) : max (-(f i)) 0 = max (f i) 0 - f i := by
    rcases le_total 0 (f i) with h | h
    · rw [max_eq_right (neg_nonpos.mpr h), max_eq_left h, sub_self]
    · rw [max_eq_left (neg_nonneg.mpr h), max_eq_right h, zero_sub]
  simp_rw [hid, sum_sub_distrib, hf, sub_zero]

theorem Balanced.realize {e : Code n ι} (he : Balanced e) :
    ∃ K : Tuple n, (∀ i, Represents (K i) (e i)) ∧ mixedMatrix K = edgeMatrix e := by
  have hk (i : Fin n) : ∃ P : PlanarBody, Represents P (e i) := by
    obtain ⟨P, hP, _, _⟩ := exists_body_of_balanced_edges (e i) rfl
      (equal_signed_parts _ (he i).1) rfl (equal_signed_parts _ (he i).2)
    exact ⟨P, hP⟩
  choose K hK using hk
  exact ⟨K, hK, represented_matrix hK⟩

theorem Boundary.realize (P : Boundary B s t) :
    ∃ K : Tuple n, (∀ i, Represents (K i) (edgeFamily P.lo P.hi i)) ∧ mixedMatrix K = B := by
  obtain ⟨K, hK, hM⟩ := P.balanced.realize
  exact ⟨K, hK, hM.trans P.edgeMatrix_eq⟩

end HeineShephard.Planar
