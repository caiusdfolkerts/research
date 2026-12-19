module

public import HeineShephard.Planar.LiftSupport
public import VolumePolynomials.HigherLiftCoordinates

/-! # A frame for higher-dimensional fibers

Adapted from Caius Folkerts' VolumePolynomials.HigherLiftFiberFrame, VolumePolynomials.HigherLiftCoordinates.
The four parameters in §5.1 are independent, in particular the two
coefficients b and c can differ.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Module VolumePolynomials
open scoped Pointwise BigOperators
namespace HeineShephard.Interaction

open VolumePolynomials.HigherLift (threeFrame threeFrameLeft sectionPlane frame_body_in_threeSpace
  sectionPlane_finrank sectionPlane_finrank_of_le sectionPlane_sup_eq_top coordinate_body_in_plane
  threeFrame_projection_positive frame_fiber_subset_plane planarTotalMap extractYZ extractXZ
  projection_planarTotal map_fiberBody_planarTotal map_body_YZ map_body_XZ correction)
open ConvexFibers FiberVolume PlanarExtrusion

structure FiberFrameData (k : ℕ) (R u b c : ℝ) where
  F : ConvexBody (Space 3 × Space k)
  B : Body 3
  C : Body 3
  J : ℝ
  J_pos : 0 < J
  P : Fin 3 → Submodule ℝ (Space 3)
  planes : ∀ i, finrank ℝ (P i) = 2
  pair_spans : ∀ i j, i ≠ j → P i ⊔ P j = ⊤
  fibers_in_plane : ∀ y, fiberSet F y ⊆ P 0
  B_in_plane : (B : Set (Space 3)) ⊆ P 1
  C_in_plane : (C : Set (Space 3)) ⊆ P 2
  projection_pos : 0 < volume.real (projection F)
  volume_identity : ∀ t : Fin 3 → ℝ, (∀ i, 0 ≤ t i) →
    J * volume.real ((t 0 • F + embedBody (U := Space k) (t 1 • B + t 2 • C) :
      ConvexBody (Space 3 × Space k)) : Set (Space 3 × Space k)) =
      evaluate (coefficients k R u b c) t

theorem exists_fiberFrameData {k : ℕ} {R u b c : ℝ} (hu : 0 < u) (hb : 0 < b) (hc : 0 < c) (hR : 0 < R)
    {K : Fin 3 → Body (3 + k)} (hK : Realizes K (coefficients k R u b c)) :
    Nonempty (FiberFrameData k R u b c) := by
  classical
  choose p hp using fun i => (K i).nonempty
  let L : Fin 3 → Body (3 + k) := fun i => translateBody (-p i) (K i)
  have hL : Realizes L (coefficients k R u b c) := hK.translate (fun i => -p i)
  have h0 (i : Fin 3) : (0 : Space (3 + k)) ∈ L i := zero_mem_translateBody_neg (hp i)
  obtain ⟨hdH, hdB, hdC, hdW, hHB, hHC⟩ := centered_dimensions hu hb hc hR hL h0
  obtain ⟨U, hUH, hWU, hdU, hdE, hsplit⟩ := lifted_subspaces hu hb hc hR hL h0
  let H := linearHull (L 0)
  let W := linearHull (L 1) ⊔ linearHull (L 2)
  let T := threeFrame W U hWU hdW hdU
  let F := mapBody T.toContinuousLinearMap (L 0)
  let B := mapBody (ContinuousLinearMap.fst ℝ (Space 3) (Space k))
    (mapBody T.toContinuousLinearMap (L 1))
  let C := mapBody (ContinuousLinearMap.fst ℝ (Space 3) (Space k))
    (mapBody T.toContinuousLinearMap (L 2))
  let P : Fin 3 → Submodule ℝ (Space 3) :=
    ![sectionPlane H W hdW, sectionPlane (linearHull (L 1)) W hdW,
      sectionPlane (linearHull (L 2)) W hdW]
  have hBW : (L 1 : Set (Space (3 + k))) ⊆ W :=
    fun _ hx => (le_sup_left : linearHull (L 1) ≤ W) (mem_linearHull hx)
  have hCW : (L 2 : Set (Space (3 + k))) ⊆ W :=
    fun _ hx => (le_sup_right : linearHull (L 2) ≤ W) (mem_linearHull hx)
  have hBembed : mapBody T.toContinuousLinearMap (L 1) = embedBody B :=
    frame_body_in_threeSpace W U hWU hdW hdU (L 1) hBW
  have hCembed : mapBody T.toContinuousLinearMap (L 2) = embedBody C :=
    frame_body_in_threeSpace W U hWU hdW hdU (L 2) hCW
  refine ⟨⟨F, B, C, LinearFrame.volumeFactor T, ?_, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact_mod_cast LinearFrame.volumeFactor_pos T
  · intro i
    fin_cases i
    · exact sectionPlane_finrank H W hdW hdE
    · exact sectionPlane_finrank_of_le (linearHull (L 1)) W le_sup_left hdW hdB
    · exact sectionPlane_finrank_of_le (linearHull (L 2)) W le_sup_right hdW hdC
  · have h01 : P 0 ⊔ P 1 = ⊤ := by
      apply sectionPlane_sup_eq_top H (linearHull (L 1)) W le_sup_left _ hdW
      change W ≤ linearHull (L 0) ⊔ linearHull (L 1)
      rw [hHB]
      exact le_top
    have h02 : P 0 ⊔ P 2 = ⊤ := by
      apply sectionPlane_sup_eq_top H (linearHull (L 2)) W le_sup_right _ hdW
      change W ≤ linearHull (L 0) ⊔ linearHull (L 2)
      rw [hHC]
      exact le_top
    have h12 : P 1 ⊔ P 2 = ⊤ :=
      sectionPlane_sup_eq_top (linearHull (L 1)) (linearHull (L 2)) W le_sup_right le_rfl hdW
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact (hij rfl).elim | exact h01 | exact h02 | exact h12 |
      exact (sup_comm _ _).trans h01 | exact (sup_comm _ _).trans h02 |
      exact (sup_comm _ _).trans h12
  · intro y
    exact frame_fiber_subset_plane H W U hWU hUH hdW hdU (L 0)
      (fun _ hx => mem_linearHull hx) y
  · exact coordinate_body_in_plane (linearHull (L 1)) W U le_sup_left hWU hdW hdU
      (L 1) (fun _ hx => mem_linearHull hx)
  · exact coordinate_body_in_plane (linearHull (L 2)) W U le_sup_right hWU hdW hdU
      (L 2) (fun _ hx => mem_linearHull hx)
  · apply threeFrame_projection_positive W U hWU hdW hdU (L 0) (L 1) (h0 0) hBW
    rw [linearHull_add (h0 0) (h0 1)]
    exact hHB
  · intro t ht
    have hsum : mapBody T.toContinuousLinearMap (weightedSum L t) =
        t 0 • F + embedBody (t 1 • B + t 2 • C) := by
      simp only [weightedSum, Fin.sum_univ_three, mapBody_add, mapBody_smul,
        hBembed, hCembed, embedBody, mapBody_add, mapBody_smul]
      exact add_assoc _ _ _
    have hv := LinearFrame.realVolume_eq_factor_mul_image T
      (weightedSum L t : Set (Space (3 + k)))
    have heq : volume.real (T '' (weightedSum L t : Set (Space (3 + k)))) =
        volume.real ((t 0 • F + embedBody (U := Space k) (t 1 • B + t 2 • C) :
          ConvexBody (Space 3 × Space k)) : Set (Space 3 × Space k)) := by
      exact congrArg (fun S : ConvexBody (Space 3 × Space k) =>
        volume.real (S : Set (Space 3 × Space k))) hsum
    rw [heq] at hv
    exact hv.symm.trans (hL t ht).symm

structure CoordinateFiberData (k : ℕ) (R u b c : ℝ) where
  F : ConvexBody (Plane × Space k)
  B : ConvexBody Plane
  C : ConvexBody Plane
  J : ℝ
  J_pos : 0 < J
  projection_pos : 0 < volume.real (projection F)
  integral_identity : ∀ t : Fin 3 → ℝ, (∀ i, 0 < t i) →
    J * (∫ y in projection F, PlanarInteraction.coordinateVolume (fiberBody F y) B C t) =
      Cubic.value R (correction k * u) b c t

theorem FiberFrameData.exists_coordinateFiberData {k : ℕ} {R u b c : ℝ}
    (D : FiberFrameData k R u b c) (htrans : D.P 0 ⊓ D.P 1 ⊓ D.P 2 = ⊥) :
    Nonempty (CoordinateFiberData k R u b c) := by
  classical
  obtain ⟨T, hT⟩ := PlaneCoordinates.exists_plane_coordinates
    (by simp [Space] : finrank ℝ (Space 3) = 3) D.P D.planes htrans
  let S : Space 3 ≃L[ℝ] PlanarInteraction.Space := T.trans PlanarInteraction.coordinateEquiv
  have hS0 (x : Space 3) : x ∈ D.P 0 ↔ (S x).1 = 0 := by
    change x ∈ D.P 0 ↔ T x 0 = 0
    exact hT 0 x
  have hS1 (x : Space 3) : x ∈ D.P 1 ↔ (S x).2.1 = 0 := by
    change x ∈ D.P 1 ↔ T x 1 = 0
    exact hT 1 x
  have hS2 (x : Space 3) : x ∈ D.P 2 ↔ (S x).2.2 = 0 := by
    change x ∈ D.P 2 ↔ T x 2 = 0
    exact hT 2 x
  let F := mapBody (planarTotalMap k S) D.F
  let B := mapBody (extractYZ.comp S.toContinuousLinearMap) D.B
  let C := mapBody (extractXZ.comp S.toContinuousLinearMap) D.C
  let j : ℝ := LinearFrame.volumeFactor S
  have hj : 0 < j := by exact_mod_cast LinearFrame.volumeFactor_pos S
  have hflat (p : Space 3 × Space k) (hp : p ∈ D.F) : (S p.1).1 = 0 :=
    (hS0 p.1).mp (D.fibers_in_plane p.2 hp)
  have hB := map_body_YZ S D.B (fun x hx => (hS1 x).mp (D.B_in_plane hx))
  have hC := map_body_XZ S D.C (fun x hx => (hS2 x).mp (D.C_in_plane hx))
  have hproj : projection F = projection D.F := projection_planarTotal S D.F
  refine ⟨⟨F, B, C, D.J * j, mul_pos D.J_pos hj, ?_, ?_⟩⟩
  · rw [hproj]
    exact D.projection_pos
  · intro t ht
    have hvol := D.volume_identity t (fun i => (ht i).le)
    rw [realVolume_scaled_sum_of_pos D.F (t 1 • D.B + t 2 • D.C) (ht 0),
      evaluate_coefficients] at hvol
    have hkdim : finrank ℝ (Space k) = k := by simp [Space]
    rw [hkdim] at hvol
    have hfiber (y : Space k) (hy : y ∈ projection D.F) :
        volume.real (t 0 • fiberBody D.F y + (t 1 • D.B + t 2 • D.C) : Set (Space 3)) =
          j * PlanarInteraction.coordinateVolume (fiberBody F y) B C t := by
      have hm := LinearFrame.realVolume_eq_factor_mul_image S
        (t 0 • fiberBody D.F y + (t 1 • D.B + t 2 • D.C) : Set (Space 3))
      have hsum : mapBody S.toContinuousLinearMap
          (t 0 • fiberBody D.F y + (t 1 • D.B + t 2 • D.C)) =
          t 0 • mapBody PlanarInteraction.embedXY (fiberBody F y) +
            t 1 • mapBody PlanarInteraction.embedYZ B + t 2 • mapBody PlanarInteraction.embedXZ C := by
        rw [mapBody_add, mapBody_add, mapBody_smul, mapBody_smul, mapBody_smul,
          map_fiberBody_planarTotal S D.F hflat hy, hB, hC, ← add_assoc]
      have heq := congrArg (fun Q : ConvexBody PlanarInteraction.Space => volume.real (Q : Set PlanarInteraction.Space)) hsum
      exact hm.trans (congrArg (fun x : ℝ => j * x) heq)
    have hint : (∫ y in projection D.F, volume.real
        (t 0 • fiberBody D.F y + (t 1 • D.B + t 2 • D.C) : Set (Space 3))) =
        j * (∫ y in projection F, PlanarInteraction.coordinateVolume (fiberBody F y) B C t) := by
      rw [hproj, ← integral_const_mul]
      apply setIntegral_congr_fun (projection_compact D.F).measurableSet
      exact hfiber
    simp only [ConvexBody.coe_add, ConvexBody.coe_smul] at hvol
    rw [hint] at hvol
    apply mul_left_cancel₀ (pow_ne_zero k (ht 0).ne')
    calc
      t 0 ^ k * (D.J * j * _) = D.J * (t 0 ^ k * (j * _)) := by ring
      _ = _ := hvol

end HeineShephard.Interaction
