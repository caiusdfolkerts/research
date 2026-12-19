module

public import HeineShephard.Planar.LiftNormalization
public import HeineShephard.Planar.LiftTransverse
public import VolumePolynomials.AveragedPlanarNormalization

/-! # Recovering the four-parameter data by averaging the fibers

Adapted from Caius Folkerts' VolumePolynomials.AveragedPlanarNormalization, VolumePolynomials.HigherLiftForward.
The four parameters in §5.1 are independent, in particular the two
coefficients b and c can differ.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Module VolumePolynomials
open scoped Pointwise BigOperators
namespace HeineShephard.Interaction

open VolumePolynomials.HigherLift (correction)
open PlanarExtrusion ConvexFibers
open PlanarInteraction (averagedCoefficients sevenTermValue_injective sevenTermValue averaged_coordinate_volume mean_fiber_area_nonnegative planar_average_coordinates)

theorem CoordinateFiberData.exists_repeatedCoefficientData {k : ℕ} {R u b c : ℝ}
    (D : CoordinateFiberData k R u b c) :
    ∃ D₀ : RepeatedCoefficientData R u b c (correction k),
      (∀ φ : MinkowskiFunctional Plane,
        φ D₀.A = uniformAverage (projection D.F) (fun y => φ (fiberBody D.F y))) ∧
      (k = 0 → volume.real (D₀.A : Set Plane) = D₀.τ / correction k) := by
  obtain ⟨A, hA, harea, hzero⟩ := planar_average_coordinates k D.F D.projection_pos
  let τ := uniformAverage (projection D.F) (fun y => volume.real (fiberBody D.F y : Set Plane))
  let M := D.J * volume.real (projection D.F)
  have heq : (fun j : Fin 7 => M * averagedCoefficients A D.B D.C τ j) =
      ![correction k * u, correction k * u, b, b, c * R, c, R + 1] := by
    apply sevenTermValue_injective
    intro t ht
    have h := D.integral_identity t ht
    rw [averaged_coordinate_volume D.F A D.B D.C D.projection_pos hA t
      (fun i => (ht i).le)] at h
    calc
      _ = D.J * (volume.real (projection D.F) *
          sevenTermValue (averagedCoefficients A D.B D.C τ) t) := by
        dsimp only [sevenTermValue, M]
        ring
      _ = Cubic.value R (correction k * u) b c t := h
      _ = _ := by
        dsimp only [Cubic.value, sevenTermValue, Matrix.cons_val]
        ring
  have hcoeff (j : Fin 7) := congrFun heq j
  let D₀ : RepeatedCoefficientData R u b c (correction k) := {
    A := A
    B := D.B
    C := D.C
    M := M
    τ := τ
    M_pos := mul_pos D.J_pos D.projection_pos
    τ_nonneg := mean_fiber_area_nonnegative D.F
    AAB := by simpa [averagedCoefficients, mul_assoc] using hcoeff 0
    AAC := by simpa [averagedCoefficients, mul_assoc] using hcoeff 1
    BBA := by simpa [averagedCoefficients, mul_assoc] using hcoeff 2
    BBC := by simpa [averagedCoefficients, mul_assoc] using hcoeff 3
    CCA := by simpa [averagedCoefficients, mul_assoc] using hcoeff 4
    CCB := by simpa [averagedCoefficients, mul_assoc] using hcoeff 5
    area_lower := by simpa only [correction, berwaldConstant] using harea
    ABC := by simpa only [averagedCoefficients, Matrix.cons_val] using hcoeff 6 }
  refine ⟨D₀, hA, ?_⟩
  intro hk
  change volume.real (A : Set Plane) = τ / correction k
  rw [hzero hk]
  subst k
  norm_num [correction, τ]

def CoordinateFiberData.repeatedCoefficientData {k : ℕ} {R u b c : ℝ}
    (D : CoordinateFiberData k R u b c) : RepeatedCoefficientData R u b c (correction k) :=
  Classical.choose D.exists_repeatedCoefficientData

theorem CoordinateFiberData.repeatedCoefficientData_average {k : ℕ} {R u b c : ℝ}
    (D : CoordinateFiberData k R u b c) (φ : MinkowskiFunctional Plane) :
    φ D.repeatedCoefficientData.A =
      uniformAverage (projection D.F) (fun y => φ (fiberBody D.F y)) :=
  (Classical.choose_spec D.exists_repeatedCoefficientData).1 φ

theorem CoordinateFiberData.repeatedCoefficientData_area_zero {k : ℕ} {R u b c : ℝ}
    (D : CoordinateFiberData k R u b c) (hk : k = 0) :
    volume.real (D.repeatedCoefficientData.A : Set Plane) =
      D.repeatedCoefficientData.τ / correction k :=
  (Classical.choose_spec D.exists_repeatedCoefficientData).2 hk

def CoordinateFiberData.normalize {k : ℕ} {R u b c : ℝ}
    (D : CoordinateFiberData k R u b c) (hu : 0 < u) (hb : 0 < b) (hc : 0 < c) : NormalizedPlanarData R u b c :=
  D.repeatedCoefficientData.normalize hu hb hc (by unfold correction; positivity)

theorem CoordinateFiberData.normalize_area_zero {k : ℕ} {R u b c : ℝ}
    (D : CoordinateFiberData k R u b c) (hu : 0 < u) (hb : 0 < b) (hc : 0 < c) (hk : k = 0) :
    volume.real ((D.normalize hu hb hc).A : Set Plane) = u * (D.normalize hu hb hc).T :=
  D.repeatedCoefficientData.normalize_area_eq hu hb hc (by unfold correction; positivity)
    (D.repeatedCoefficientData_area_zero hk)


theorem normalized {k : ℕ} {R u b c : ℝ} (hR : 1 < R) (hu : 0 < u)
    (hb : 0 < b) (hc : 0 < c) (h : coefficients k R u b c ∈ VolumeLocus 3 (3+k)) :
    ∃ D : NormalizedPlanarData R u b c, k = 0 → volume.real (D.A : Set Plane) = u*D.T := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨F⟩ := exists_fiberFrameData hu hb hc (zero_lt_one.trans hR) hK
  obtain ⟨C⟩ := F.exists_coordinateFiberData (F.transverse hu hb hc hR)
  exact ⟨C.normalize hu hb hc, C.normalize_area_zero hu hb hc⟩

end HeineShephard.Interaction
