module

public import HeineShephard.Planar.Approximation

/-! # The ordered Gram characterization of mixed-area matrices

All weights are quantified, including zero. We identify ℝ² in its finite
coordinate representation with the product plane by a volume-preserving
linear equivalence. Thus no area scale factor enters the comparison with
the original volume-polynomial locus.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset MeasureTheory
open VolumePolynomials VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarCorner
open scoped Pointwise
namespace HeineShephard.Planar

variable {n : ℕ} {B C : Mat n}

/-- Ordinary quadratic evaluation. Off-diagonal coefficients occur twice. -/
def quad (B : Mat n) (t : Vec n) := ∑ i, ∑ j, t i * B i j * t j

/-- Mixed-area realization by actual nonempty compact convex sets. -/
def IsMixedArea (B : Mat n) : Prop :=
  ∃ K : Fin n → Body 2, ∀ t : Vec n, (∀ i, 0 ≤ t i) → quad B t = volumeFunction K t

def coord : Space 2 ≃L[ℝ] Point := ContinuousLinearEquiv.finTwoArrow ℝ ℝ

def toPlane (K : Body 2) := mapBody coord.toContinuousLinearMap K

def fromPlane (P : PlanarBody) := mapBody coord.symm.toContinuousLinearMap P

theorem toPlane_fromPlane (P : PlanarBody) : toPlane (fromPlane P) = P := by
  apply ConvexBody.ext
  simp [toPlane, fromPlane, Set.image_image]

theorem volume_toPlane (K : Body 2) : volume.real (toPlane K : Set Point) = bodyVolume K := by
  have hc : MeasurePreserving coord volume volume := volume_preserving_finTwoArrow ℝ
  have h := hc.measure_preimage (toPlane K).isCompact.measurableSet.nullMeasurableSet
  change volume (coord ⁻¹' (coord '' (K : Set (Space 2)))) = volume (toPlane K : Set Point) at h
  rw [Set.preimage_image_eq _ coord.injective] at h
  exact congrArg ENNReal.toReal h.symm

theorem toPlane_weightedSum (K : Fin n → Body 2) (t : Vec n) :
    toPlane (weightedSum K t) = ∑ i, t i • toPlane (K i) := by
  change mapBodyHom coord.toContinuousLinearMap (∑ i, t i • K i) = _
  rw [map_sum]
  exact sum_congr rfl fun i _ => mapBody_smul _ _ _

theorem quad_mixedMatrix (K : Fin n → Body 2) (t : Vec n) (ht : ∀ i, 0 ≤ t i) :
    quad (mixedMatrix (toPlane ∘ K)) t = volumeFunction K t := by
  rw [volumeFunction, ← volume_toPlane, toPlane_weightedSum]
  have he := form_eq_mixedArea volume (toPlane ∘ K) t t ht ht
  rw [form_apply, mixedArea_diagonal volume plane_finrank] at he
  exact he

theorem quad_bilin (B : Mat n) (t : Vec n) :
    quad B t = B.toBilin'Aux t t := (Matrix.toBilin'_apply B t t).symm

theorem eq_of_quad_nonneg (hB : B.IsSymm) (hC : C.IsSymm)
    (h : ∀ t : Vec n, (∀ i, 0 ≤ t i) → quad B t = quad C t) : B = C := by
  classical
  have hu (i : Fin n) (j : Fin n) : 0 ≤ (Pi.single i (1 : ℝ) : Vec n) j := by
    by_cases he : j = i <;> simp [he]
  have hd (i : Fin n) : B i i = C i i := by
    simpa only [quad_bilin, Matrix.toBilin'Aux_single] using h _ (hu i)
  ext i j
  have he := h (Pi.single i 1 + Pi.single j 1) (fun a => add_nonneg (hu i a) (hu j a))
  simp only [quad_bilin, map_add, LinearMap.add_apply, Matrix.toBilin'Aux_single] at he
  have hbij : B j i = B i j := congrFun (congrFun hB i) j
  have hcij : C j i = C i j := congrFun (congrFun hC i) j
  linarith [hd i, hd j]

theorem realize_fromPlane {K : Tuple n} (h : mixedMatrix K = B) :
    ∀ t : Vec n, (∀ i, 0 ≤ t i) → quad B t = volumeFunction (fromPlane ∘ K) t := by
  intro t ht
  rw [← quad_mixedMatrix _ _ ht, ← h]
  have he : toPlane ∘ (fromPlane ∘ K) = K := funext fun i => toPlane_fromPlane (K i)
  rw [he]

theorem isMixedArea_iff_matrix (hB : B.IsSymm) :
    IsMixedArea B ↔ ∃ K : Tuple n, mixedMatrix K = B := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨toPlane ∘ K, eq_of_quad_nonneg (mixedMatrix_symm _) hB ?_⟩
    intro t ht
    exact (quad_mixedMatrix K t ht).trans (hK t ht).symm
  · rintro ⟨K, h⟩
    exact ⟨fromPlane ∘ K, realize_fromPlane h⟩

/-- The characterization in Theorem 3.2. -/
theorem ordered_gram_criterion (hn : 0 < n) (hB : B.IsSymm) :
    IsMixedArea B ↔ OrderedGram B :=
  (isMixedArea_iff_matrix hB).trans (mixedMatrix_iff_orderedGram hn)

theorem OrderedGram.symm (h : OrderedGram B) : B.IsSymm := by
  obtain ⟨K, rfl⟩ := h.realize
  exact mixedMatrix_symm K

/-- The same criterion for a coefficient array whose polynomial is tᵀBt. -/
theorem ordered_gram_locus (hn : 0 < n) (hB : B.IsSymm) (c : Coefficients n 2)
    (hc : ∀ t, evaluate c t = quad B t) :
    c ∈ VolumeLocus n 2 ↔ OrderedGram B := by
  rw [← ordered_gram_criterion hn hB, mem_volumeLocus]
  simp only [IsMixedArea, Realizes, hc]

end HeineShephard.Planar
