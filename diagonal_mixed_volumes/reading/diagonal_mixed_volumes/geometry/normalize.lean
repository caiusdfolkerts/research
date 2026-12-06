module

public import volume_polynomials

@[expose] public section

/-!
# A common affine position for outer lattice approximation

The maximal-volume simplex of the total Minkowski sum provides both the
bounding box for the individual summands and the inscribed coordinate cube
for their sum. Each original coefficient acquires the same positive factor.
-/

open Set MeasureTheory VolumePolynomials
open scoped BigOperators Pointwise

namespace Diagonal.Geometry

/-- Small bodies and degenerate summands are allowed. Only the total body
is required to have positive ambient volume. -/
theorem exists_lattice_normalization {n d : ℕ} (hd : 0 < d)
    {K : Fin n → Body d} {c : Coefficients n d} (hc : Realizes K c)
    (hvol : 0 < bodyVolume (∑ i, K i)) :
    ∃ (L : Fin n → Body d) (r : ℝ), 0 < r ∧ Realizes L (r • c) ∧
      (∀ i, (L i : Set (Space d)) ⊆ Icc 0 (fun _ => 2)) ∧
      ∃ a : Space d, ∀ x ∈ Icc (0 : Space d) (fun _ => (d : ℝ)⁻¹),
        a + x ∈ ∑ i, L i := by
  classical
  let S : Body d := ∑ i, K i
  have hS : 0 < volume (S : Set (Space d)) :=
    (ENNReal.toReal_pos_iff.mp hvol).1
  have hspan : affineSpan ℝ (S : Set (Space d)) = ⊤ :=
    (S.convex.addHaar_pos_iff_affineSpan_eq_top (μ := volume)).mp hS
  obtain ⟨b, hb, hcoord⟩ := S.isCompact.exists_affineBasis_abs_coord_le_one
    (ι := Fin (d + 1)) hspan (by simp)
  let T := droppedCoordinateEquiv b
  let f : Space d →L[ℝ] Space d := T.linear.toContinuousLinearEquiv.toContinuousLinearMap
  have hfdet : LinearMap.det f.toLinearMap ≠ 0 := by
    change LinearMap.det T.linear.toLinearMap ≠ 0
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hf (u : Space d) : f u = T (u + b 0) := by
    change T.linear u = T (u + b 0)
    have H := T.map_vadd (b 0) u
    simpa only [vadd_eq_add, T, droppedCoordinateEquiv_zero_vertex, add_zero] using H.symm
  obtain ⟨p, hp, hsum⟩ := (mem_sum_body K (b 0)).mp (hb 0)
  let P (i : Fin n) : Body d := translateBody (-p i) (K i)
  let M (i : Fin n) : Body d := mapBody f (P i)
  let L (i : Fin n) : Body d := translateBody 1 (M i)
  have hP : ∑ i, P i = translateBody (-(b 0)) S := by
    simpa only [weightedSum_one, one_smul, Finset.sum_neg_distrib, hsum, P, S] using
      weightedSum_translate K (fun i => -p i) (fun _ => 1)
  have hM : (↑(∑ i, M i : Body d) : Set (Space d)) = T '' (S : Set (Space d)) := by
    have hmap : ∑ i, M i = mapBody f (∑ i, P i) :=
      (map_sum (mapBodyHom f) P Finset.univ).symm
    rw [hmap, hP, mapBody_translate, affine_image_eq_translate_linear_image]
    have hbase : f (-b 0) = T 0 := by simpa using hf (-b 0)
    rw [hbase]
  have hM0 (i : Fin n) : (0 : Space d) ∈ M i :=
    ⟨0, zero_mem_translateBody_neg (hp i), map_zero f⟩
  have hbox (i : Fin n) (x : Space d) (hx : x ∈ M i) (j : Fin d) : |x j| ≤ 1 := by
    have hx' : x ∈ (↑(∑ i, M i : Body d) : Set (Space d)) :=
      body_le_sum_of_zero_mem M hM0 i hx
    rw [hM] at hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    exact hcoord y hy j.succ
  refine ⟨L, |LinearMap.det f.toLinearMap|, abs_pos.mpr hfdet,
    ((hc.translate fun i => -p i).map f).translate (fun _ => 1), ?_, ?_⟩
  · intro i x hx
    have hx' := (mem_translateBody (1 : Space d) (M i) x).mp hx
    have hbounds (j : Fin d) : -(1 : ℝ) ≤ x j - 1 ∧ x j - 1 ≤ 1 :=
      abs_le.mp (hbox i (x - 1) hx' j)
    exact ⟨fun j => by have H := (hbounds j).1; change 0 ≤ x j; linarith,
      fun j => by have H := (hbounds j).2; change x j ≤ 2; linarith⟩
  · let a : Space d := ∑ _ : Fin n, (1 : Space d)
    refine ⟨a, ?_⟩
    have hL : ∑ i, L i = translateBody a (∑ i, M i) := by
      simpa only [weightedSum_one, one_smul, L, a] using
        weightedSum_translate M (fun _ => (1 : Space d)) (fun _ => 1)
    intro x hx
    have hx' : x ∈ (↑(∑ i, M i : Body d) : Set (Space d)) := by
      rw [hM]
      exact smallCube_subset_coordinate_image hd S b hb hx
    rw [hL, mem_translateBody, add_sub_cancel_left]
    exact hx'

end Diagonal.Geometry
