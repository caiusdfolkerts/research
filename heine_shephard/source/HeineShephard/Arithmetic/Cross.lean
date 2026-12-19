module

public import VolumePolynomials.CrossPlaneVolume

/-!
# Volume of two bodies in transverse planes meeting in a line

Adapted from Caius Folkerts' `VolumePolynomials/CrossPlaneVolume.lean`
(see `volume_polynomials/assembly_part01.lean`). The two transverse
directions may now be arbitrary finite-dimensional spaces.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory VolumePolynomials VolumePolynomials.PlanarExtrusion
open scoped Pointwise ENNReal

namespace HeineShephard.Arithmetic.Cross

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def firstPlane (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] : (ℝ × E) →L[ℝ] ℝ × (E × G) where
  toFun p := (p.1, (p.2, 0))
  map_add' p q := by ext <;> simp
  map_smul' r p := by ext <;> simp
  cont := by fun_prop

def secondPlane (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] : (ℝ × F) →L[ℝ] ℝ × (G × F) where
  toFun p := (p.1, (0, p.2))
  map_add' p q := by ext <;> simp
  map_smul' r p := by ext <;> simp
  cont := by fun_prop

def planeSum (A : Set (ℝ × E)) (B : Set (ℝ × F)) : Set (ℝ × (E × F)) := firstPlane F '' A + secondPlane E '' B

theorem planeSum_compact {A : Set (ℝ × E)} {B : Set (ℝ × F)} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (planeSum A B) :=
  (hA.image (firstPlane F).continuous).add (hB.image (secondPlane E).continuous)

theorem fiber_planeSum (A : Set (ℝ × E)) (B : Set (ℝ × F)) (y : E) (z : F) :
    fiber (planeSum A B) (y, z) = fiber A y + fiber B z := by
  first
  | ext x
    constructor
    · rintro ⟨a, ⟨⟨u, v⟩, huv, rfl⟩, b, ⟨⟨r, s⟩, hrs, rfl⟩, heq⟩
      have hv : v = y := by
        first
        | simpa [firstPlane, secondPlane] using
            (congrArg (fun p : (ℝ × (E × F)) => p.2.1) heq)
      have hs : s = z := by
        first
        | simpa [firstPlane, secondPlane] using
            (congrArg (fun p : (ℝ × (E × F)) => p.2.2) heq)
      subst v
      subst s
      exact ⟨u, huv, r, hrs, by
        simpa [firstPlane, secondPlane] using congrArg Prod.fst heq⟩
    · rintro ⟨u, hu, v, hv, huv⟩
      refine ⟨firstPlane F (u, y), ⟨(u, y), hu, rfl⟩,
        secondPlane E (v, z), ⟨(v, z), hv, rfl⟩, ?_⟩
      ext <;> simp [firstPlane, secondPlane, huv]

theorem fiber_measure_planeSum {A : Set (ℝ × E)} {B : Set (ℝ × F)}
    (hA : IsCompact A) (hB : IsCompact B) (hcA : Convex ℝ A) (hcB : Convex ℝ B)
    (y : E) (z : F) :
    volume (fiber (planeSum A B) (y, z)) =
      volume (fiber A y) * (projection B).indicator (fun _ => (1 : ℝ≥0∞)) z +
      (projection A).indicator (fun _ => (1 : ℝ≥0∞)) y * volume (fiber B z) := by
  first
  | classical
    rw [fiber_planeSum]
    by_cases hy : y ∈ projection A
    · by_cases hz : z ∈ projection B
      · simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hz, mul_one, one_mul]
        exact CrossPlaneVolume.length_add_nonempty_intervals (fiber_compact hA y) (fiber_compact hB z)
          (fiber_convex hcA y) (fiber_convex hcB z)
          ((fiber_nonempty_iff A y).mpr hy) ((fiber_nonempty_iff B z).mpr hz)
      · have hempty : fiber B z = ∅ := Set.not_nonempty_iff_eq_empty.mp
          (fun h => hz ((fiber_nonempty_iff B z).mp h))
        simp [hempty, Set.indicator_of_notMem hz]
    · have hempty : fiber A y = ∅ := Set.not_nonempty_iff_eq_empty.mp
        (fun h => hy ((fiber_nonempty_iff A y).mp h))
      simp [hempty, Set.indicator_of_notMem hy]

variable [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
  [IsLocallyFiniteMeasure (volume : Measure E)] [MeasureSpace F] [BorelSpace F]
  [SecondCountableTopology F] [IsLocallyFiniteMeasure (volume : Measure F)]

/-- The exact product-volume identity, including empty and degenerate sets. -/
theorem volume_planeSum {A : Set (ℝ × E)} {B : Set (ℝ × F)}
    (hA : IsCompact A) (hB : IsCompact B) (hcA : Convex ℝ A) (hcB : Convex ℝ B) :
    volume (planeSum A B) =
      volume A * volume (projection B) + volume (projection A) * volume B := by
  first
  | have ha : Measurable (fun y => volume (fiber A y)) :=
      measurable_measure_prodMk_right hA.measurableSet
    have hb : Measurable (fun z => volume (fiber B z)) :=
      measurable_measure_prodMk_right hB.measurableSet
    have hpA : IsCompact (projection A) := hA.image continuous_snd
    have hpB : IsCompact (projection B) := hB.image continuous_snd
    have hia : Measurable ((projection A).indicator (fun _ => (1 : ℝ≥0∞))) :=
      measurable_const.indicator hpA.measurableSet
    have hib : Measurable ((projection B).indicator (fun _ => (1 : ℝ≥0∞))) :=
      measurable_const.indicator hpB.measurableSet
    have hvolA : (∫⁻ y : E, volume (fiber A y)) = volume A :=
      (Measure.prod_apply_symm hA.measurableSet).symm
    have hvolB : (∫⁻ z : F, volume (fiber B z)) = volume B :=
      (Measure.prod_apply_symm hB.measurableSet).symm
    calc
      volume (planeSum A B) = ∫⁻ p : E × F, volume (fiber (planeSum A B) p) :=
        Measure.prod_apply_symm (planeSum_compact hA hB).measurableSet
      _ = ∫⁻ p : E × F,
          volume (fiber A p.1) * (projection B).indicator (fun _ => (1 : ℝ≥0∞)) p.2 +
          (projection A).indicator (fun _ => (1 : ℝ≥0∞)) p.1 * volume (fiber B p.2) :=
        lintegral_congr (fun p => fiber_measure_planeSum hA hB hcA hcB p.1 p.2)
      _ = (∫⁻ p : E × F,
          volume (fiber A p.1) * (projection B).indicator (fun _ => (1 : ℝ≥0∞)) p.2) +
          ∫⁻ p : E × F,
          (projection A).indicator (fun _ => (1 : ℝ≥0∞)) p.1 * volume (fiber B p.2) :=
        lintegral_add_left ((ha.comp measurable_fst).mul (hib.comp measurable_snd)) _
      _ = (∫⁻ y, volume (fiber A y)) *
          (∫⁻ z, (projection B).indicator (fun _ => (1 : ℝ≥0∞)) z) +
          (∫⁻ y, (projection A).indicator (fun _ => (1 : ℝ≥0∞)) y) *
          ∫⁻ z, volume (fiber B z) := by
        rw [Measure.volume_eq_prod, lintegral_prod_mul ha.aemeasurable hib.aemeasurable,
          lintegral_prod_mul hia.aemeasurable hb.aemeasurable]
      _ = volume A * volume (projection B) + volume (projection A) * volume B := by
        rw [hvolA, hvolB,
          lintegral_indicator_const hpA.measurableSet,
          lintegral_indicator_const hpB.measurableSet, one_mul, one_mul]

theorem realVolume_planeSum {A : Set (ℝ × E)} {B : Set (ℝ × F)}
    (hA : IsCompact A) (hB : IsCompact B) (hcA : Convex ℝ A) (hcB : Convex ℝ B) :
    volume.real (planeSum A B) =
      volume.real A * volume.real (projection B) + volume.real (projection A) * volume.real B := by
  first
  | have hpA : IsCompact (projection A) := hA.image continuous_snd
    have hpB : IsCompact (projection B) := hB.image continuous_snd
    have h := congrArg ENNReal.toReal (volume_planeSum hA hB hcA hcB)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top hA.measure_ne_top hpB.measure_ne_top)
        (ENNReal.mul_ne_top hpA.measure_ne_top hB.measure_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at h
    exact h

end HeineShephard.Arithmetic.Cross
