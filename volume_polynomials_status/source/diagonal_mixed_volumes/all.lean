module

public import diagonal_mixed_volumes.geometry_foundations


/- BEGIN SOURCE: volume_polynomials/polytope_cone_first_variation.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # First variation on one fixed old facet cone

The moving body is the actual Minkowski sum. The proof uses the exact radial
endpoint off the lower-dimensional intersections, a uniform polynomial bound,
and dominated convergence. The support maximizer is an actual point of the
added compact body, whose existence follows from compactness.
-/

noncomputable section
open Set Filter MeasureTheory Module
open scoped Pointwise Topology BigOperators

-- The supplied kernel MeasureSpace determines its measurable-space structure.
-- Give that projection priority over the inherited ambient subtype instance.
attribute [local instance 1100] MeasureSpace.toMeasurableSpace

namespace DiagonalVolumePolynomials.PolytopeConeFirstVariation

open HalfspacePyramids LinearFrame FacetAlmostEverywhere PolytopeRadialGeometry
open RadialSectorDecomposition ClippedConeVolume ConeDerivative

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

def movingFrame (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1)
    (A : Set E) (t : ℝ) : Set (ℝ × LinearMap.ker (l i).toLinearMap) :=
  continuousEquiv (l i) v hv '' (body l + t • A)

theorem movingFrame_compact (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E)
    (hv : l i v = 1) (hS : IsCompact (body l)) {A : Set E} (hA : IsCompact A)
    (t : ℝ) : IsCompact (movingFrame l i v hv A t) :=
  (hS.add (hA.smul t)).image (continuousEquiv (l i) v hv).continuous

theorem radialSlice_moving_bounds
    (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1)
    {A : Set E} (hA0 : (0 : E) ∈ A) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ a ∈ A, l i a ≤ C) (k : ℕ)
    {y : LinearMap.ker (l i).toLinearMap} (hy : y ∈ facetBase l i v)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / ((k + 1 : ℕ) : ℝ) ≤ radialSlice k (1 + C) (movingFrame l i v hv A t) y ∧
      radialSlice k (1 + C) (movingFrame l i v hv A t) y ≤
        (1 + t * C) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  first
  | have hq := facetBase_point_mem_face l i v hv hy
    constructor
    · simpa only [one_pow] using power_le_radialSlice_of_lower_bound k
        (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ 1 + C)
        (movingFrame l i v hv A t) y (by
          intro r hr hr1
          rw [movingFrame, radialMap_mem_frame_image_iff]
          exact body_subset_add_smul l hA0 t
            ((convex_body l).smul_mem_of_zero_mem (zero_mem_body l) hq.1 ⟨hr, hr1⟩))
    · apply radialSlice_le_power_of_upper_bound k (by positivity)
        (by nlinarith : 1 + t * C ≤ 1 + C)
      intro r hr hrK
      rw [movingFrame, radialMap_mem_frame_image_iff] at hrK
      rcases hrK with ⟨s, hs, z, ⟨a, ha, rfl⟩, heq⟩
      have he := congrArg (l i) heq
      simp only [map_add, map_smul, smul_eq_mul, hq.2, mul_one] at he
      have hb := mul_le_mul_of_nonneg_left (hbound a ha) ht
      linarith [hs i]

theorem radialSlice_moving_zero
    (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1)
    {A : Set E} (hA0 : (0 : E) ∈ A) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ a ∈ A, l i a ≤ C) (k : ℕ)
    {y : LinearMap.ker (l i).toLinearMap} (hy : y ∈ facetBase l i v) :
    radialSlice k (1 + C) (movingFrame l i v hv A 0) y = 1 / ((k + 1 : ℕ) : ℝ) := by
  first
  | have h := radialSlice_moving_bounds l i v hv hA0 hC hbound k hy (t := 0)
      le_rfl zero_le_one
    simp only [zero_mul, add_zero, one_pow] at h
    exact le_antisymm h.2 h.1

theorem radialSlice_moving_quotient_bound
    (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1)
    {A : Set E} (hA0 : (0 : E) ∈ A) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ a ∈ A, l i a ≤ C) (k : ℕ)
    {y : LinearMap.ker (l i).toLinearMap} (hy : y ∈ facetBase l i v)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    |(radialSlice k (1 + C) (movingFrame l i v hv A t) y -
        radialSlice k (1 + C) (movingFrame l i v hv A 0) y) / t| ≤ C * (1 + C) ^ k := by
  first
  | rw [radialSlice_moving_zero l i v hv hA0 hC hbound k hy]
    have hb := radialSlice_moving_bounds l i v hv hA0 hC hbound k hy ht.le ht1
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hb.1) ht.le)]
    calc
      (radialSlice k (1 + C) (movingFrame l i v hv A t) y - 1 / ((k + 1 : ℕ) : ℝ)) / t ≤
          ((1 + t * C) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) -
            1 / ((k + 1 : ℕ) : ℝ)) / t :=
        div_le_div_of_nonneg_right (sub_le_sub_right hb.2 _) ht.le
      _ = ((1 + t * C) ^ (k + 1) - 1) / (((k + 1 : ℕ) : ℝ) * t) := by ring
      _ ≤ _ := radialPower_quotient_bound k hC ht ht1

theorem tendsto_radialSlice_moving_quotient
    (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1)
    {A : Set E} (hA : Convex ℝ A) (hA0 : (0 : E) ∈ A)
    {a : E} (ha : a ∈ A) (hmax : ∀ x ∈ A, l i x ≤ l i a)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ A, l i x ≤ C) (k : ℕ)
    {y : LinearMap.ker (l i).toLinearMap} (hy : y ∈ facetBase l i v)
    (hstrict : ∀ j, j ≠ i → l j (v + y.val) < 1) :
    Tendsto (fun t : ℝ =>
      (radialSlice k (1 + C) (movingFrame l i v hv A t) y -
        radialSlice k (1 + C) (movingFrame l i v hv A 0) y) / t)
      (𝓝[>] 0) (𝓝 (l i a)) := by
  first
  | have hc : 0 ≤ l i a := by simpa using hmax 0 hA0
    have hcC : l i a ≤ C := hbound a ha
    have hevent := (eventually_radial_mem_iff l i
      (facetBase_point_mem_face l i v hv hy) hstrict hA hA0 ha hmax).filter_mono
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (show ∀ᶠ t : ℝ in 𝓝 0, t < 1 from Iio_mem_nhds zero_lt_one)
    apply (tendsto_radialPower_quotient k (l i a)).congr'
    filter_upwards [hevent, self_mem_nhdsWithin, hlt] with t ht ht0 ht1
    change 0 < t at ht0
    have hlam : 0 ≤ 1 + t * l i a := by positivity
    have hlamR : 1 + t * l i a ≤ 1 + C := by nlinarith
    rw [radialSlice_moving_zero l i v hv hA0 hC hbound k hy,
      radialSlice_eq_power_of_interval k hlam hlamR (movingFrame l i v hv A t) y]
    intro r hr
    rw [movingFrame, radialMap_mem_frame_image_iff]
    exact ht r hr

section Measure

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- The actual integral over one old facet has right derivative equal to its
support displacement times its actual lower-dimensional Haar measure. -/
theorem tendsto_facet_integral_quotient
    (l : ι → E →L[ℝ] ℝ) (hl : Function.Injective l) (hS : IsCompact (body l))
    (i : ι) (v : E) (hv : l i v = 1)
    {A : Set E} (hAcompact : IsCompact A) (hA : Convex ℝ A) (hA0 : (0 : E) ∈ A)
    {a : E} (ha : a ∈ A) (hmax : ∀ x ∈ A, l i x ≤ l i a)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ A, l i x ≤ C)
    [MeasureSpace (LinearMap.ker (l i).toLinearMap)]
    [BorelSpace (LinearMap.ker (l i).toLinearMap)]
    [Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l i).toLinearMap))] :
    Tendsto (fun t : ℝ =>
      ((∫ y in facetBase l i v, radialSlice (finrank ℝ (LinearMap.ker (l i).toLinearMap))
          (1 + C) (movingFrame l i v hv A t) y) -
        ∫ y in facetBase l i v, radialSlice (finrank ℝ (LinearMap.ker (l i).toLinearMap))
          (1 + C) (movingFrame l i v hv A 0) y) / t)
      (𝓝[>] 0) (𝓝 (l i a * volume.real (facetBase l i v))) := by
  first
  | let k := finrank ℝ (LinearMap.ker (l i).toLinearMap)
    let B := facetBase l i v
    let μ : Measure (LinearMap.ker (l i).toLinearMap) := volume.restrict B
    let F : ℝ → (LinearMap.ker (l i).toLinearMap) → ℝ :=
      fun t => radialSlice k (1 + C) (movingFrame l i v hv A t)
    have hB := facetBase_compact l hS i v hv
    letI : IsFiniteMeasure μ := ⟨by
      simpa only [μ, B, Measure.restrict_apply_univ] using hB.measure_lt_top⟩
    have hFi (t : ℝ) : Integrable (F t) μ :=
      integrableOn_radialSlice k (by positivity) hB
        (IsCompact.measurableSet (movingFrame_compact l i v hv hS hAcompact t))
    have hbound' : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ y ∂μ,
        |(F t y - F 0 y) / t| ≤ C * (1 + C) ^ k := by
      first
      | have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
          Filter.Eventually.filter_mono nhdsWithin_le_nhds
            (show ∀ᶠ t : ℝ in 𝓝 0, t < 1 from Iio_mem_nhds zero_lt_one)
        filter_upwards [self_mem_nhdsWithin, hlt] with t ht ht1
        filter_upwards [ae_restrict_mem hB.measurableSet] with y hy
        exact radialSlice_moving_quotient_bound l i v hv hA0 hC hbound k hy ht ht1.le
    have hlim : ∀ᵐ y ∂μ, Tendsto (fun t : ℝ => (F t y - F 0 y) / t)
        (𝓝[>] 0) (𝓝 (l i a)) := by
      first
      | filter_upwards [ae_restrict_mem hB.measurableSet,
          ae_strict_other_facets l hl hS i v hv volume] with y hy hstrict
        exact tendsto_radialSlice_moving_quotient l i v hv hA hA0 ha hmax hC hbound k hy hstrict
    have h := tendsto_integral_difference_quotient μ F (fun _ => l i a)
      (C * (1 + C) ^ k) (hFi 0) (Eventually.of_forall hFi) hbound' hlim
    simpa only [F, k, μ, B, integral_const, measureReal_restrict_apply_univ,
      smul_eq_mul, mul_comm] using h

end Measure
end DiagonalVolumePolynomials.PolytopeConeFirstVariation
end -- closes the original EOF section from source line 16
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/polytope_cone_first_variation.lean -/

/- BEGIN SOURCE: volume_polynomials/polytope_first_variation.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Actual first variation of a finite halfspace polytope

The derivative is proved by summing fixed old facet sectors. Each coefficient
is the actual Haar change-of-frame factor times the actual facet-base measure.
No mixed-volume formula, divergence theorem, or cancellation of moving facet
derivatives is assumed.
-/

noncomputable section
open Set Filter MeasureTheory Module
open scoped Pointwise Topology BigOperators

-- Keep the specified facet measures and their Borel structures on the same
-- measurable space when the facet is presented as an ambient subtype.
attribute [local instance 1100] MeasureSpace.toMeasurableSpace

namespace DiagonalVolumePolynomials.PolytopeFirstVariation

open HalfspacePyramids LinearFrame FacetAlmostEverywhere PolytopeRadialGeometry
open RadialSectorDecomposition ClippedConeVolume PolytopeConeFirstVariation
open DiagonalOAI.Paper092

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [Fintype ι]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

section GivenFacetMeasures

variable (l : ι → E →L[ℝ] ℝ)
  [∀ i, MeasureSpace (LinearMap.ker (l i).toLinearMap)]
  [∀ i, BorelSpace (LinearMap.ker (l i).toLinearMap)]
  [∀ i, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l i).toLinearMap))]

def facetWeight (i : ι) (v : E) (hv : l i v = 1) : ℝ :=
  (volumeFactor (continuousEquiv (l i) v hv) : ℝ) * volume.real (facetBase l i v)

theorem facetWeight_nonneg (i : ι) (v : E) (hv : l i v = 1) :
    0 ≤ facetWeight l i v hv :=
  mul_nonneg (NNReal.coe_nonneg _) measureReal_nonneg

theorem realVolume_add_smul_translate (S A : Set E) (a : E) (t : ℝ) :
    volume.real (S + t • (({a} : Set E) + A)) = volume.real (S + t • A) := by
  first
  | rw [smul_add, Set.smul_set_singleton,
      show S + (({t • a} : Set E) + t • A) = ({t • a} : Set E) + (S + t • A) by ac_rfl,
      Set.singleton_add]
    simp only [measureReal_def, Set.image_add_left, measure_preimage_add]

theorem sector_volume_identity (hS : IsCompact (body l)) (i : ι)
    (v : E) (hv : l i v = 1) {A : Set E} (hA : IsCompact A)
    {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    volume.real ((body l + t • A) ∩ radialTruncation R (face l i)) =
      (volumeFactor (continuousEquiv (l i) v hv) : ℝ) *
        ∫ y in facetBase l i v, radialSlice (finrank ℝ (LinearMap.ker (l i).toLinearMap))
          R (movingFrame l i v hv A t) y := by
  first
  | rw [realVolume_eq_factor_mul_image (continuousEquiv (l i) v hv),
      image_sector_intersection_frame]
    change (volumeFactor (continuousEquiv (l i) v hv) : ℝ) *
      volume.real (clippedCone R (facetBase l i v) (movingFrame l i v hv A t)) = _
    rw [realVolume_clippedCone hR (facetBase_compact l hS i v hv)
      (IsCompact.isClosed (movingFrame_compact l i v hv hS hA t))]

theorem tendsto_sector_volume_quotient
    (hl : Function.Injective l) (hS : IsCompact (body l))
    (i : ι) (v : E) (hv : l i v = 1)
    {A : Set E} (hAcompact : IsCompact A) (hA : Convex ℝ A) (hA0 : (0 : E) ∈ A)
    {a : E} (ha : a ∈ A) (hmax : ∀ x ∈ A, l i x ≤ l i a)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ A, l i x ≤ C) :
    Tendsto (fun t : ℝ =>
      (volume.real ((body l + t • A) ∩ radialTruncation (1 + C) (face l i)) -
        volume.real ((body l + (0 : ℝ) • A) ∩ radialTruncation (1 + C) (face l i))) / t)
      (𝓝[>] 0) (𝓝 (facetWeight l i v hv * l i a)) := by
  first
  | have h := Filter.Tendsto.const_mul
      (volumeFactor (continuousEquiv (l i) v hv) : ℝ)
      (tendsto_facet_integral_quotient l hl hS i v hv hAcompact hA hA0 ha hmax hC hbound)
    have heq : (volumeFactor (continuousEquiv (l i) v hv) : ℝ) *
        (l i a * volume.real (facetBase l i v)) = facetWeight l i v hv * l i a := by
      first
      | unfold facetWeight
        ring
    rw [heq] at h
    apply h.congr'
    exact Eventually.of_forall fun t => by
      dsimp only
      rw [sector_volume_identity l hS i v hv hAcompact (by positivity) t,
        sector_volume_identity l hS i v hv hAcompact (by positivity) 0]
      ring

/-- First variation for any compact convex added set containing the origin.
All support values on the right are the actual suprema on that set. -/
theorem tendsto_volume_quotient_centered
    (hl : Function.Injective l) (hS : IsCompact (body l))
    (v : ι → E) (hv : ∀ i, l i (v i) = 1)
    {A : Set E} (hAcompact : IsCompact A) (hA : Convex ℝ A) (hA0 : (0 : E) ∈ A) :
    Tendsto (fun t : ℝ => (volume.real (body l + t • A) - volume.real (body l)) / t)
      (𝓝[>] 0)
      (𝓝 (∑ i, facetWeight l i (v i) (hv i) * SupportGeometry.support A (l i))) := by
  first
  | classical
    obtain ⟨C, hC, hbound⟩ := exists_uniform_normal_bound l hAcompact
    choose a ha hsupp using fun i => SupportGeometry.exists_support hAcompact ⟨0, hA0⟩ (l i)
    have hmax (i : ι) (x : E) (hx : x ∈ A) : l i x ≤ l i (a i) := by
      first
      | rw [hsupp i]
        exact SupportGeometry.le_support hAcompact (l i) hx
    let f : ι → ℝ → ℝ := fun i t =>
      volume.real ((body l + t • A) ∩ radialTruncation (1 + C) (face l i))
    have hlim (i : ι) :
        Tendsto (fun t : ℝ => (f i t - f i 0) / t) (𝓝[>] 0)
          (𝓝 (facetWeight l i (v i) (hv i) * SupportGeometry.support A (l i))) := by
      first
      | rw [← hsupp i]
        exact tendsto_sector_volume_quotient l hl hS i (v i) (hv i) hAcompact hA hA0
          (ha i) (hmax i) hC (fun x hx => (le_abs_self _).trans (hbound i x hx))
    have hsum := tendsto_finsetSum Finset.univ (fun i _ => hlim i)
    have hdecomp {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
        volume.real (body l + t • A) = ∑ i, f i t := by
      first
      | apply realVolume_eq_sum_sector_intersections l hl hS (by positivity)
          (hS.add (hAcompact.smul t))
        intro x hx
        apply Iff.mpr (mem_smul_body_iff l (by positivity : 0 < 1 + C) x)
        have hx' := add_smul_subset_smul_body l hC ht
          (fun i a ha => (le_abs_self _).trans (hbound i a ha)) hx
        have hb := Iff.mp (mem_smul_body_iff l (by positivity : 0 < 1 + t * C) x) hx'
        intro i
        exact (hb i).trans (by nlinarith)
    have hzero : body l + (0 : ℝ) • A = body l := by
      first
      | rw [Set.zero_smul_set ⟨0, hA0⟩]
        simp
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (show ∀ᶠ t : ℝ in 𝓝 0, t < 1 from Iio_mem_nhds zero_lt_one)
    apply hsum.congr'
    filter_upwards [self_mem_nhdsWithin, hlt] with t ht ht1
    rw [hdecomp ht.le ht1.le, ← hzero, hdecomp le_rfl zero_le_one,
      ← Finset.sum_sub_distrib, Finset.sum_div]

/-- The balance identity follows from actual translation invariance applied to
the two oppositely oriented segments. It is not an assumed divergence theorem. -/
theorem facet_balance
    (hl : Function.Injective l) (hS : IsCompact (body l))
    (v : ι → E) (hv : ∀ i, l i (v i) = 1) (a : E) :
    (∑ i, facetWeight l i (v i) (hv i) * l i a) = 0 := by
  first
  | have hp := tendsto_volume_quotient_centered l hl hS v hv
      (SupportGeometry.isCompact_segment (0 : E) a) (convex_segment (0 : E) a)
      (left_mem_segment ℝ (0 : E) a)
    have hm := tendsto_volume_quotient_centered l hl hS v hv
      (SupportGeometry.isCompact_segment (0 : E) (-a)) (convex_segment (0 : E) (-a))
      (left_mem_segment ℝ (0 : E) (-a))
    have htranslate : segment ℝ (0 : E) a = ({a} : Set E) + segment ℝ (0 : E) (-a) := by
      first
      | rw [Set.singleton_add]
        change segment ℝ (0 : E) a = a +ᵥ segment ℝ (0 : E) (-a)
        rw [vadd_segment]
        simp only [vadd_eq_add, add_zero, add_neg_cancel]
        exact segment_symm ℝ 0 a
    have hsame (t : ℝ) : volume.real (body l + t • segment ℝ (0 : E) a) =
        volume.real (body l + t • segment ℝ (0 : E) (-a)) := by
      first
      | rw [htranslate, realVolume_add_smul_translate]
    have heq := tendsto_nhds_unique hp (hm.congr' (Eventually.of_forall fun t => by
      dsimp only
      rw [hsame]))
    simp only [SupportGeometry.support_segment, map_zero, map_neg] at heq
    have hmax (x : ℝ) : max 0 x - max 0 (-x) = x := by
      first
      | by_cases hx : 0 ≤ x
        · rw [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), sub_zero]
        · have hx' : x ≤ 0 := (lt_of_not_ge hx).le
          rw [max_eq_left hx', max_eq_right (neg_nonneg.mpr hx'), zero_sub, neg_neg]
    calc
      (∑ i, facetWeight l i (v i) (hv i) * l i a) =
          ∑ i, facetWeight l i (v i) (hv i) * (max 0 (l i a) - max 0 (-l i a)) := by
        first
        | simp only [hmax]
      _ = (∑ i, facetWeight l i (v i) (hv i) * max 0 (l i a)) -
          ∑ i, facetWeight l i (v i) (hv i) * max 0 (-l i a) := by
        first
        | simp only [mul_sub, Finset.sum_sub_distrib]
      _ = 0 := sub_eq_zero.mpr heq

/-- Full first variation for an arbitrary nonempty compact convex added set.
The support values and Haar facet weights retain their literal meanings. -/
theorem tendsto_volume_quotient
    (hl : Function.Injective l) (hS : IsCompact (body l))
    (v : ι → E) (hv : ∀ i, l i (v i) = 1)
    {A : Set E} (hAcompact : IsCompact A) (hA : Convex ℝ A) (hAne : A.Nonempty) :
    Tendsto (fun t : ℝ => (volume.real (body l + t • A) - volume.real (body l)) / t)
      (𝓝[>] 0)
      (𝓝 (∑ i, facetWeight l i (v i) (hv i) * SupportGeometry.support A (l i))) := by
  first
  | classical
    obtain ⟨a, ha⟩ := hAne
    let A' : Set E := ({-a} : Set E) + A
    have hA'compact : IsCompact A' := isCompact_singleton.add hAcompact
    have hA' : Convex ℝ A' := (convex_singleton (-a)).add hA
    have hA'0 : (0 : E) ∈ A' := ⟨-a, rfl, a, ha, neg_add_cancel a⟩
    have hsupp (i : ι) : SupportGeometry.support A' (l i) =
        -l i a + SupportGeometry.support A (l i) := by
      first
      | dsimp only [A']
        rw [SupportGeometry.support_add isCompact_singleton (singleton_nonempty _)
          hAcompact ⟨a, ha⟩]
        simp [SupportGeometry.support, map_neg]
    have h := tendsto_volume_quotient_centered l hl hS v hv hA'compact hA' hA'0
    have hsum : (∑ i, facetWeight l i (v i) (hv i) * SupportGeometry.support A' (l i)) =
        ∑ i, facetWeight l i (v i) (hv i) * SupportGeometry.support A (l i) := by
      first
      | simp_rw [hsupp, mul_add, mul_neg]
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, facet_balance l hl hS v hv a,
          neg_zero, zero_add]
    rw [hsum] at h
    apply h.congr'
    exact Eventually.of_forall fun t => by
      dsimp only
      rw [show A' = ({-a} : Set E) + A from rfl, realVolume_add_smul_translate]

theorem hasDerivWithinAt_volume
    (hl : Function.Injective l) (hS : IsCompact (body l))
    (v : ι → E) (hv : ∀ i, l i (v i) = 1)
    {A : Set E} (hAcompact : IsCompact A) (hA : Convex ℝ A) (hAne : A.Nonempty) :
    HasDerivWithinAt (fun t : ℝ => volume.real (body l + t • A))
      (∑ i, facetWeight l i (v i) (hv i) * SupportGeometry.support A (l i)) (Ioi 0) 0 := by
  first
  | apply (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0 : ℝ) ∉ Ioi 0)).mpr
    have hzero : body l + (0 : ℝ) • A = body l := by
      first
      | rw [Set.zero_smul_set hAne]
        simp
    change Tendsto (fun t : ℝ => slope (fun s : ℝ => volume.real (body l + s • A)) 0 t) _ _
    simpa only [slope_def_field, hzero, sub_zero] using
      tendsto_volume_quotient l hl hS v hv hAcompact hA hAne

end GivenFacetMeasures

/-- Canonical actual Haar measures on the facet kernels, so the final endpoint
has no unprovided family of lower-dimensional measures as a hypothesis. -/
def canonicalFacetWeight (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1) : ℝ :=
  letI : ∀ j, MeasureSpace (LinearMap.ker (l j).toLinearMap) := fun _ => ⟨Measure.addHaar⟩
  letI : ∀ j, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l j).toLinearMap)) :=
    fun _ => by change Measure.IsAddHaarMeasure Measure.addHaar; infer_instance
  facetWeight l i v hv

theorem canonicalFacetWeight_nonneg (l : ι → E →L[ℝ] ℝ)
    (i : ι) (v : E) (hv : l i v = 1) : 0 ≤ canonicalFacetWeight l i v hv := by
  first
  | letI : ∀ j, MeasureSpace (LinearMap.ker (l j).toLinearMap) := fun _ => ⟨Measure.addHaar⟩
    letI : ∀ j, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l j).toLinearMap)) :=
      fun _ => by change Measure.IsAddHaarMeasure Measure.addHaar; infer_instance
    exact facetWeight_nonneg l i v hv

theorem firstVariation_coefficient_mono (l : ι → E →L[ℝ] ℝ)
    (v : ι → E) (hv : ∀ i, l i (v i) = 1)
    {A B : Set E} (hA : A.Nonempty) (hB : IsCompact B) (hAB : A ⊆ B) :
    (∑ i, canonicalFacetWeight l i (v i) (hv i) * SupportGeometry.support A (l i)) ≤
      ∑ i, canonicalFacetWeight l i (v i) (hv i) * SupportGeometry.support B (l i) := by
  first
  | apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (canonicalFacetWeight_nonneg l i (v i) (hv i))
    exact SupportGeometry.support_le hA (l i)
      (fun x hx => SupportGeometry.le_support hB (l i) (hAB hx))

theorem first_variation (l : ι → E →L[ℝ] ℝ)
    (hl : Function.Injective l) (hS : IsCompact (body l))
    (v : ι → E) (hv : ∀ i, l i (v i) = 1)
    {A : Set E} (hAcompact : IsCompact A) (hA : Convex ℝ A) (hAne : A.Nonempty) :
    HasDerivWithinAt (fun t : ℝ => volume.real (body l + t • A))
      (∑ i, canonicalFacetWeight l i (v i) (hv i) * SupportGeometry.support A (l i))
      (Ioi 0) 0 := by
  first
  | letI : ∀ j, MeasureSpace (LinearMap.ker (l j).toLinearMap) := fun _ => ⟨Measure.addHaar⟩
    letI : ∀ j, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l j).toLinearMap)) :=
      fun _ => by change Measure.IsAddHaarMeasure Measure.addHaar; infer_instance
    exact hasDerivWithinAt_volume l hl hS v hv hAcompact hA hAne

end DiagonalVolumePolynomials.PolytopeFirstVariation
end -- closes the original EOF section from source line 17
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/polytope_first_variation.lean -/

/- BEGIN SOURCE: volume_polynomials/polyhedral_support.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Finite halfspace systems and generic support heights

The exceptional support vectors form a finite union of proper linear
subspaces. Outside this union every feasible active system is independent,
and at an extreme point it is an actual coordinate system. This is the
linear-algebraic content of the simple-polytope perturbation argument in
Schneider, *Convex Bodies*, Lemmas 2.4.13--2.4.14.

No assertion about mixed volumes is assumed or encoded in these definitions.
-/

noncomputable section
open Set Filter Module
open scoped Topology Pointwise BigOperators

namespace DiagonalVolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

def body (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) : Set E :=
  {x | ∀ i, l i x ≤ h i}

theorem body_convex (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) :
    Convex ℝ (body l h) := by
  first
  | have he (i : ι) : (l i).toLinearMap ⁻¹' Iic (h i) = {x : E | l i x ≤ h i} := by
      ext x
      simp only [mem_preimage, mem_Iic, ContinuousLinearMap.coe_coe, mem_ofPred_eq]
    simpa only [body, Set.ofPred_forall, he] using
      (convex_iInter fun i => (convex_Iic (h i)).linear_preimage (l i).toLinearMap)

theorem body_isClosed (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) :
    IsClosed (body l h) := by
  first
  | simpa only [body, Set.ofPred_forall] using
      (isClosed_iInter fun i => isClosed_le (l i).continuous (continuous_const (y := h i)))

def restriction (s : Finset ι) : (ι → ℝ) →ₗ[ℝ] (s → ℝ) where
  toFun h i := h i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evaluation (l : ι → E →L[ℝ] ℝ) (s : Finset ι) : E →ₗ[ℝ] (s → ℝ) :=
  LinearMap.pi (fun i : s => (l i).toLinearMap)

@[simp] theorem restriction_apply (s : Finset ι) (h : ι → ℝ) (i : s) :
    restriction s h i = h i := rfl

@[simp] theorem evaluation_apply (l : ι → E →L[ℝ] ℝ)
    (s : Finset ι) (x : E) (i : s) : evaluation l s x i = l i x := rfl

theorem restriction_surjective (s : Finset ι) : Function.Surjective (restriction s) := by
  first
  | intro r
    refine ⟨fun i => if hi : i ∈ s then r ⟨i, hi⟩ else 0, ?_⟩
    funext i
    simp only [restriction_apply, dif_pos i.property]

/-- Heights on `s` that are jointly attained by some point of the ambient
space. If the active equations are dependent, this is a proper subspace. -/
def compatibleHeights (l : ι → E →L[ℝ] ℝ) (s : Finset ι) :
    Submodule ℝ (ι → ℝ) := (evaluation l s).range.comap (restriction s)

theorem mem_compatibleHeights (l : ι → E →L[ℝ] ℝ) (s : Finset ι) (h : ι → ℝ) :
    h ∈ compatibleHeights l s ↔ ∃ x : E, ∀ i ∈ s, l i x = h i := by
  first
  | constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, fun i hi => congrFun hx ⟨i, hi⟩⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, funext fun i => hx i i.property⟩

theorem compatibleHeights_ne_top (l : ι → E →L[ℝ] ℝ) (s : Finset ι)
    (hs : ¬ Function.Surjective (evaluation l s)) : compatibleHeights l s ≠ ⊤ := by
  first
  | intro heq
    apply hs
    intro r
    obtain ⟨h, hh⟩ := restriction_surjective s r
    have hm : h ∈ compatibleHeights l s := by rw [heq]; trivial
    obtain ⟨x, hx⟩ := hm
    exact ⟨x, hx.trans hh⟩

def Generic (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) : Prop :=
  ∀ s : Finset ι, h ∈ compatibleHeights l s →
    Function.Surjective (evaluation l s)

open scoped Classical in
theorem generic_eq_iInter (l : ι → E →L[ℝ] ℝ) :
    {h | Generic l h} = ⋂ s : Finset ι,
      if Function.Surjective (evaluation l s) then Set.univ
      else (compatibleHeights l s : Set (ι → ℝ))ᶜ := by
  first
  | classical
    ext h
    simp only [Generic, mem_setOf_eq, mem_iInter]
    apply forall_congr'
    intro s
    by_cases hs : Function.Surjective (evaluation l s) <;> simp [hs]

theorem isOpen_generic (l : ι → E →L[ℝ] ℝ) : IsOpen {h | Generic l h} := by
  first
  | classical
    rw [generic_eq_iInter]
    apply isOpen_iInter_of_finite
    intro s
    split_ifs
    · exact isOpen_univ
    · exact (compatibleHeights l s).closed_of_finiteDimensional.isOpen_compl

/-- Generic support vectors occur in every nonempty open subset of the full
space of heights; no restriction of the number of facets is imposed. -/
theorem dense_generic (l : ι → E →L[ℝ] ℝ) : Dense {h | Generic l h} := by
  first
  | classical
    rw [generic_eq_iInter]
    apply dense_iInter_of_isOpen
    · intro s
      split_ifs
      · exact isOpen_univ
      · exact (compatibleHeights l s).closed_of_finiteDimensional.isOpen_compl
    · intro s
      split_ifs with hs
      · exact dense_univ
      · apply interior_eq_empty_iff_dense_compl.mp
        apply Set.not_nonempty_iff_eq_empty.mp
        intro hi
        exact compatibleHeights_ne_top l s hs
          ((compatibleHeights l s).eq_top_of_nonempty_interior' hi)

def active (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) (x : E) : Finset ι :=
  Finset.univ.filter fun i => l i x = h i

@[simp] theorem mem_active (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) (x : E) (i : ι) :
    i ∈ active l h x ↔ l i x = h i := by simp [active]

/-- A point with the same active equalities as an extreme point must equal
that extreme point. The proof uses a two-sided sufficiently small segment. -/
theorem extreme_active_unique (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    {x y : E} (hx : x ∈ (body l h).extremePoints ℝ)
    (hy : ∀ i, l i x = h i → l i y = h i) : y = x := by
  first
  | have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i,
        l i x < h i → l i (x + t • (y - x)) < h i := by
      apply Filter.eventually_all.mpr
      intro i
      by_cases hi : l i x < h i
      · have ht : ∀ᶠ t : ℝ in 𝓝 0, l i (x + t • (y - x)) < h i :=
          (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hi)
        filter_upwards [ht] with t ht
        exact fun _ => ht
      · exact Filter.Eventually.of_forall fun _ hi' => (hi hi').elim
    obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp hnear
    have hpert (t : ℝ) (ht : dist t 0 < ε) : x + t • (y - x) ∈ body l h := by
      intro i
      rcases (hx.1 i).lt_or_eq with hi | hi
      · exact (hsmall ht i hi).le
      · simp only [map_add, map_smul, map_sub, smul_eq_mul, hi, hy i hi,
          sub_self, mul_zero, add_zero, le_refl]
    have hp : dist (ε / 2) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have hm : dist (-(ε / 2)) 0 < ε := by simpa using hp
    have he := hx.2 (hpert (ε / 2) hp)
      (show x - (ε / 2) • (y - x) ∈ body l h by
        simpa only [neg_smul, ← sub_eq_add_neg] using hpert (-(ε / 2)) hm)
      (mem_openSegment_add_sub (𝕜 := ℝ) x ((ε / 2) • (y - x)))
    have hz : (ε / 2) • (y - x) = 0 := add_left_cancel (he.trans (add_zero x).symm)
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (ne_of_gt (half_pos hε)))

theorem active_evaluation_injective (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    {v : E} (hv : v ∈ (body l h).extremePoints ℝ) :
    Function.Injective (evaluation l (active l h v)) := by
  first
  | intro x y hxy
    have hz : v + (x - y) = v := by
      apply extreme_active_unique l h hv
      intro i hi
      have he : l i x = l i y := congrFun hxy ⟨i, (mem_active l h v i).mpr hi⟩
      simp [map_add, map_sub, hi, he]
    have hzero : x - y = 0 := add_left_cancel (hz.trans (add_zero v).symm)
    exact sub_eq_zero.mp hzero

theorem active_evaluation_bijective (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hg : Generic l h) {v : E} (hv : v ∈ (body l h).extremePoints ℝ) :
    Function.Bijective (evaluation l (active l h v)) := by
  first
  | refine ⟨active_evaluation_injective l h hv, hg (active l h v) ?_⟩
    exact (mem_compatibleHeights l _ h).mpr ⟨v, fun i hi => (mem_active l h v i).mp hi⟩

/-- The finite type of sets of normals that give an ambient coordinate system. -/
def BasisIndex (l : ι → E →L[ℝ] ℝ) :=
  {s : Finset ι // Function.Bijective (evaluation l s)}

instance basisIndex_fintype (l : ι → E →L[ℝ] ℝ) : Fintype (BasisIndex l) := by
  classical
  change Fintype {s : Finset ι // Function.Bijective (evaluation l s)}
  exact Fintype.ofFinite _

def coordinates (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l) : E ≃L[ℝ] (b.val → ℝ) :=
  (LinearEquiv.ofBijective (evaluation l b.val) b.property).toContinuousLinearEquiv

@[simp] theorem coordinates_apply (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l)
    (x : E) (i : b.val) : coordinates l b x i = l i x := rfl

def vertexMap (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l) : (ι → ℝ) →L[ℝ] E :=
  ((coordinates l b).symm.toLinearMap.comp (restriction b.val)).toContinuousLinearMap

@[simp] theorem vertexMap_active (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l)
    (h : ι → ℝ) (i : b.val) : l i (vertexMap l b h) = h i := by
  first
  | change (coordinates l b ((coordinates l b).symm (restriction b.val h))) i = h i
    simp only [ContinuousLinearEquiv.apply_symm_apply, restriction_apply]

theorem vertexMap_unique (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l)
    (h : ι → ℝ) {x : E} (hx : ∀ i ∈ b.val, l i x = h i) :
    vertexMap l b h = x := by
  first
  | apply (coordinates l b).injective
    funext i
    exact (vertexMap_active l b h i).trans (hx i i.property).symm

theorem extreme_eq_vertexMap (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hg : Generic l h) {v : E} (hv : v ∈ (body l h).extremePoints ℝ) :
    ∃ b : BasisIndex l, vertexMap l b h = v := by
  first
  | refine ⟨⟨active l h v, active_evaluation_bijective l h hg hv⟩, ?_⟩
    exact vertexMap_unique l _ h (fun i hi => (mem_active l h v i).mp hi)

theorem vertexMap_mem_extremePoints (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l)
    (h : ι → ℝ) (hv : vertexMap l b h ∈ body l h) :
    vertexMap l b h ∈ (body l h).extremePoints ℝ := by
  first
  | refine ⟨hv, ?_⟩
    intro x hx y hy hseg
    apply (coordinates l b).injective
    funext i
    have he : IsExposed ℝ (body l h) ((l i).toExposed (body l h)) :=
      ContinuousLinearMap.toExposed.isExposed
    have hve : vertexMap l b h ∈ (l i).toExposed (body l h) := by
      refine ⟨hv, fun z hz => ?_⟩
      rw [vertexMap_active]
      exact hz i
    have hxe := he.isExtreme.left_mem_of_mem_openSegment hx hy hve hseg
    have hmax := hxe.2 (vertexMap l b h) hv
    rw [vertexMap_active] at hmax
    exact (le_antisymm (hx i) hmax).trans (vertexMap_active l b h i).symm

theorem finite_extremePoints (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) :
    ((body l h).extremePoints ℝ).Finite := by
  first
  | have hinj : Set.InjOn (active l h) ((body l h).extremePoints ℝ) := by
      intro x hx y _ hxy
      apply (extreme_active_unique l h hx ?_).symm
      intro i hi
      have hm := (mem_active l h x i).mpr hi
      rw [hxy] at hm
      exact (mem_active l h y i).mp hm
    exact (Set.toFinite (Set.univ : Set (Finset ι))).of_injOn
      (fun _ _ => Set.mem_univ _) hinj

theorem body_eq_convexHull_extremePoints (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hc : IsCompact (body l h)) :
    body l h = convexHull ℝ ((body l h).extremePoints ℝ) := by
  first
  | have he := closure_convexHull_extremePoints hc (body_convex l h)
    rw [(finite_extremePoints l h).isClosed_convexHull ℝ |>.closure_eq] at he
    exact he.symm

theorem generic_active_card (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hg : Generic l h) {v : E} (hv : v ∈ (body l h).extremePoints ℝ) :
    (active l h v).card = finrank ℝ E := by
  first
  | let b : BasisIndex l := ⟨active l h v, active_evaluation_bijective l h hg hv⟩
    have he := (coordinates l b).toLinearEquiv.finrank_eq
    simpa only [Module.finrank_pi, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe] using he.symm

end DiagonalVolumePolynomials.PolyhedralSupport
end -- closes the original EOF section from source line 25
end -- closes the original EOF section from source line 10
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/polyhedral_support.lean -/

/- BEGIN SOURCE: volume_polynomials/facet_weight_pyramid.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# First variation in fixed, unnormalized facet coordinates

The normalization is justified through actual pyramid volumes. For a facet
at normalized height one, its first-variation weight is the ambient dimension
times its radial pyramid volume. Computing that same pyramid in a fixed
unnormalized frame multiplies the fixed facet weight by its height. The
inverse height in the support function cancels it. Thus no identification of
different kernel measures is assumed or hidden in a change of coordinates.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise BigOperators

-- Let the explicitly supplied kernel measure choose its Borel measurable
-- structure before the generic measurable-space instance for a subtype.
attribute [local instance 1100] MeasureSpace.toMeasurableSpace

namespace DiagonalVolumePolynomials.FacetWeightPyramid

open HalfspacePyramids LinearFrame FacetAlmostEverywhere PolytopeFirstVariation
open DiagonalOAI.Paper092

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [Fintype ι]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem facetWeight_eq_dimension_mul_pyramid
    (l : ι → E →L[ℝ] ℝ)
    [∀ i, MeasureSpace (LinearMap.ker (l i).toLinearMap)]
    [∀ i, BorelSpace (LinearMap.ker (l i).toLinearMap)]
    [∀ i, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l i).toLinearMap))]
    (hS : IsCompact (body l)) (i : ι) (v : E) (hv : l i v = 1) :
    facetWeight l i v hv = (finrank ℝ E : ℝ) *
      volume.real (PyramidVolume.radialHull (face l i)) := by
  first
  | have he := PyramidVolume.realVolume_radialHull_of_equiv
      (continuousEquiv (l i) v hv) (face_compact l hS i)
      (fun x hx => (show l i x = 1 from hx.2))
    rw [← facetBase_eq_image l i v hv, abs_one, mul_one,
      finrank_kernel_add_one (l i) v hv] at he
    have hd : (finrank ℝ E : ℝ) ≠ 0 := by
      first
      | have hn : finrank ℝ E ≠ 0 := by
          rw [← finrank_kernel_add_one (l i) v hv]
          omega
        exact_mod_cast hn
    rw [he, facetWeight]
    field_simp [hd]

theorem canonicalFacetWeight_eq_dimension_mul_pyramid
    (l : ι → E →L[ℝ] ℝ) (hS : IsCompact (body l))
    (i : ι) (v : E) (hv : l i v = 1) :
    canonicalFacetWeight l i v hv = (finrank ℝ E : ℝ) *
      volume.real (PyramidVolume.radialHull (face l i)) := by
  first
  | letI : ∀ j, MeasureSpace (LinearMap.ker (l j).toLinearMap) := fun _ => ⟨Measure.addHaar⟩
    letI : ∀ j, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l j).toLinearMap)) :=
      fun _ => by change Measure.IsAddHaarMeasure Measure.addHaar; infer_instance
    exact facetWeight_eq_dimension_mul_pyramid l hS i v hv

def normalized (u : ι → E →L[ℝ] ℝ) (h : ι → ℝ) (i : ι) : E →L[ℝ] ℝ :=
  (h i)⁻¹ • u i

def fixedFace (u : ι → E →L[ℝ] ℝ) (h : ι → ℝ) (i : ι) : Set E :=
  {x | x ∈ PolyhedralSupport.body u h ∧ u i x = h i}

theorem normalized_body (u : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i) : body (normalized u h) = PolyhedralSupport.body u h := by
  first
  | ext x
    apply forall_congr'
    intro i
    change (h i)⁻¹ * u i x ≤ 1 ↔ u i x ≤ h i
    rw [← div_eq_inv_mul, div_le_one (hp i)]

theorem normalized_face (u : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i) (i : ι) : face (normalized u h) i = fixedFace u h i := by
  first
  | ext x
    change (x ∈ body (normalized u h) ∧ (h i)⁻¹ * u i x = 1) ↔ _
    rw [normalized_body u h hp, ← div_eq_inv_mul, div_eq_one_iff_eq (hp i).ne']
    rfl

theorem normalized_injective (u : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i)
    (hrel : ∀ i j {c : ℝ}, 0 < c → u i = c • u j → i = j) :
    Function.Injective (normalized u h) := by
  first
  | intro i j hij
    apply hrel i j (div_pos (hp i) (hp j))
    have he := congrArg (fun f : E →L[ℝ] ℝ => h i • f) hij
    simpa only [normalized, smul_smul, mul_inv_cancel₀ (hp i).ne', one_smul,
      div_eq_mul_inv] using he

theorem normalized_unit (u : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i) (i : ι) (v : E) (hv : u i v = 1) :
    normalized u h i (h i • v) = 1 := by
  first
  | simp only [normalized, ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul,
      hv, mul_one, inv_mul_cancel₀ (hp i).ne', mul_inv_cancel₀ (hp i).ne']

section FixedMeasures

variable (u : ι → E →L[ℝ] ℝ)
  [∀ i, MeasureSpace (LinearMap.ker (u i).toLinearMap)]
  [∀ i, BorelSpace (LinearMap.ker (u i).toLinearMap)]
  [∀ i, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (u i).toLinearMap))]

def fixedFacetBase (h : ι → ℝ) (i : ι) (v : E) (hv : u i v = 1) :
    Set (LinearMap.ker (u i).toLinearMap) :=
  Prod.snd '' (continuousEquiv (u i) v hv '' fixedFace u h i)

def fixedFacetWeight (h : ι → ℝ) (i : ι) (v : E) (hv : u i v = 1) : ℝ :=
  (volumeFactor (continuousEquiv (u i) v hv) : ℝ) * volume.real (fixedFacetBase u h i v hv)

theorem dimension_mul_pyramid_eq_height_mul_weight
    (h : ι → ℝ) (hp : ∀ i, 0 < h i) (hS : IsCompact (PolyhedralSupport.body u h))
    (i : ι) (v : E) (hv : u i v = 1) :
    (finrank ℝ E : ℝ) * volume.real (PyramidVolume.radialHull (fixedFace u h i)) =
      h i * fixedFacetWeight u h i v hv := by
  first
  | have hface : IsCompact (fixedFace u h i) :=
      hS.inter_right (isClosed_eq (u i).continuous continuous_const)
    have he := PyramidVolume.realVolume_radialHull_of_equiv
      (continuousEquiv (u i) v hv) hface (fun x hx => hx.2)
    rw [abs_of_pos (hp i), finrank_kernel_add_one (u i) v hv] at he
    have hd : (finrank ℝ E : ℝ) ≠ 0 := by
      first
      | have hn : finrank ℝ E ≠ 0 := by
          rw [← finrank_kernel_add_one (u i) v hv]
          omega
        exact_mod_cast hn
    rw [he, fixedFacetWeight, fixedFacetBase]
    field_simp [hd]

theorem normalized_weight_mul_support (h : ι → ℝ) (hp : ∀ i, 0 < h i)
    (hS : IsCompact (PolyhedralSupport.body u h)) (i : ι) (v : E) (hv : u i v = 1)
    (A : Set E) :
    canonicalFacetWeight (normalized u h) i (h i • v) (normalized_unit u h hp i v hv) *
      SupportGeometry.support A (normalized u h i) =
        fixedFacetWeight u h i v hv * SupportGeometry.support A (u i) := by
  first
  | have hSn : IsCompact (body (normalized u h)) := by rwa [normalized_body u h hp]
    rw [canonicalFacetWeight_eq_dimension_mul_pyramid (normalized u h) hSn,
      normalized_face u h hp,
      dimension_mul_pyramid_eq_height_mul_weight u h hp hS i v hv]
    have hs : SupportGeometry.support A (normalized u h i) =
        (h i)⁻¹ * SupportGeometry.support A (u i) := by
      first
      | unfold SupportGeometry.support normalized
        rw [show ((h i)⁻¹ • u i) '' A = (h i)⁻¹ • (u i '' A) by
          ext y; simp only [Set.mem_image, Set.mem_smul_set, ContinuousLinearMap.smul_apply];
          constructor
          · rintro ⟨x, hx, rfl⟩; exact ⟨u i x, ⟨x, hx, rfl⟩, rfl⟩
          · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩]
        simpa only [smul_eq_mul] using
          Real.sSup_smul_of_nonneg (inv_nonneg.mpr (hp i).le) (u i '' A)
    rw [hs]
    field_simp [(hp i).ne']

/-- First variation with arbitrary positive heights and fixed lower-dimensional
kernel spaces. Every weight is a literal frame factor times a literal facet
measure, so it is suitable for exact coefficient comparison. -/
theorem first_variation_fixed_heights
    (h : ι → ℝ) (hp : ∀ i, 0 < h i)
    (hrel : ∀ i j {c : ℝ}, 0 < c → u i = c • u j → i = j)
    (hS : IsCompact (PolyhedralSupport.body u h))
    (v : ι → E) (hv : ∀ i, u i (v i) = 1)
    {A : Set E} (hAc : IsCompact A) (hA : Convex ℝ A) (hAne : A.Nonempty) :
    HasDerivWithinAt (fun t : ℝ => volume.real (PolyhedralSupport.body u h + t • A))
      (∑ i, fixedFacetWeight u h i (v i) (hv i) * SupportGeometry.support A (u i))
      (Ioi 0) 0 := by
  first
  | have hSn : IsCompact (body (normalized u h)) := by rwa [normalized_body u h hp]
    have hd := PolytopeFirstVariation.first_variation (normalized u h)
      (normalized_injective u h hp hrel) hSn (fun i => h i • v i)
      (fun i => normalized_unit u h hp i (v i) (hv i)) hAc hA hAne
    rw [normalized_body u h hp] at hd
    have he : (∑ i, canonicalFacetWeight (normalized u h) i (h i • v i)
        (normalized_unit u h hp i (v i) (hv i)) * SupportGeometry.support A (normalized u h i)) =
        ∑ i, fixedFacetWeight u h i (v i) (hv i) * SupportGeometry.support A (u i) :=
      Finset.sum_congr rfl (fun i _ => normalized_weight_mul_support u h hp hS i (v i) (hv i) A)
    rw [he] at hd
    exact hd

end FixedMeasures
end DiagonalVolumePolynomials.FacetWeightPyramid
end -- closes the original EOF section from source line 22
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/facet_weight_pyramid.lean -/

/- BEGIN SOURCE: volume_polynomials/mixed_facet_identity.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # The mixed-facet identity from genuine first variation

The first-variable coefficient is identified on the entire positive orthant,
then its squarefree coefficient is extracted. Lower-dimensional coefficient
nonnegativity comes from the proved volume-polynomial theorem, not from
pointwise comparison of unrelated polynomials.
-/

noncomputable section
open Set Filter MeasureTheory Module MvPolynomial
open scoped BigOperators Pointwise Topology

namespace DiagonalVolumePolynomials.PolytopeGeometry

open DiagonalOAI.Paper092
open LinearFrame FacetWeightPyramid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def facetFrameFactor (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) : ℝ :=
  letI : MeasureSpace (LinearMap.ker l.toLinearMap) := ⟨kernelMeasure l⟩
  letI : Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker l.toLinearMap)) :=
    kernelMeasure_isAddHaarMeasure l
  volumeFactor (continuousEquiv l v hv)

theorem facetFrameFactor_nonneg (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    0 ≤ facetFrameFactor l v hv := by
  first
  | letI : MeasureSpace (LinearMap.ker l.toLinearMap) := ⟨kernelMeasure l⟩
    letI : Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker l.toLinearMap)) :=
      kernelMeasure_isAddHaarMeasure l
    exact NNReal.coe_nonneg _

def facetDerivativePolynomial {n : ℕ} (K : Fin n → ConvexBody E)
    (D : FixedFacets (fun j => (K j : Set E)))
    (v : Fin D.count → E) (hv : ∀ i, D.normal i (v i) = 1) (A : ConvexBody E) :
    MvPolynomial (Fin n) ℝ :=
  ∑ i, C (facetFrameFactor (D.normal i) (v i) (hv i) *
      SupportGeometry.support (A : Set E) (D.normal i)) *
    volumePolynomial (kernelMeasure (D.normal i))
      (fun j => kernelBody (K j) (D.normal i) (v i) (hv i))

theorem firstVariableCoefficient_eq_facetPolynomial {n : ℕ}
    (K : Fin n → ConvexBody E) (D : FixedFacets (fun j => (K j : Set E)))
    (h0 : ∀ j, (0 : E) ∈ K j) (hint : (0 : E) ∈ interior (∑ j, (K j : Set E)))
    (v : Fin D.count → E) (hv : ∀ i, D.normal i (v i) = 1) (A : ConvexBody E) :
    firstVariableCoefficient (volumePolynomial volume (Fin.cons A K)) =
      facetDerivativePolynomial K D v hv A := by
  first
  | classical
    letI : ∀ i, MeasureSpace (LinearMap.ker (D.normal i).toLinearMap) :=
      fun i => ⟨kernelMeasure (D.normal i)⟩
    letI : ∀ i, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (D.normal i).toLinearMap)) :=
      fun i => kernelMeasure_isAddHaarMeasure (D.normal i)
    apply MvPolynomial.funext_set (fun _ => Ioi (0 : ℝ)) (fun _ => Ioi_infinite 0)
    intro t ht'
    have ht : ∀ j, 0 < t j := fun j => ht' j (mem_univ j)
    have hp : ∀ i, 0 < D.height t i :=
      D.height_pos (fun j => (K j).isCompact) h0 hint t ht
    have hbody : PolyhedralSupport.body D.normal (D.height t) =
        (↑(∑ j, t j • K j) : Set E) := by
      first
      | rw [coe_sum_body]
        exact (D.body_eq t ht).symm
    have hS : IsCompact (PolyhedralSupport.body D.normal (D.height t)) := by
      first
      | rw [hbody]
        exact (∑ j, t j • K j).isCompact
    have hface (i : Fin D.count) : fixedFace D.normal (D.height t) i =
        (D.normal i).toExposed (∑ j, t j • (K j : Set E)) := by
      first
      | have hc : IsCompact (∑ j, t j • (K j : Set E)) := by
          simpa only [coe_sum_body, ConvexBody.coe_smul] using (∑ j, t j • K j).isCompact
        have hn : (∑ j, t j • (K j : Set E)).Nonempty := by
          simpa only [coe_sum_body, ConvexBody.coe_smul] using (∑ j, t j • K j).nonempty
        rw [exposed_eq_support_level hc hn,
          ← D.height_eq_support (fun j => (K j).isCompact) (fun j => (K j).nonempty) t ht i]
        unfold fixedFace
        rw [hbody, coe_sum_body]
        rfl
    have hbase (i : Fin D.count) : fixedFacetBase D.normal (D.height t) i (v i) (hv i) =
        (↑(∑ j, t j • kernelBody (K j) (D.normal i) (v i) (hv i)) :
          Set (LinearMap.ker (D.normal i).toLinearMap)) := by
      first
      | rw [fixedFacetBase, hface, image_exposed_positive_sum K _ _ _ t ht]
    have hd := first_variation_fixed_heights D.normal (D.height t) hp
      D.positive_ray_injective hS v hv A.isCompact A.convex A.nonempty
    rw [hbody] at hd
    have he := eval_firstVariableCoefficient_eq_of_volume_derivative volume A K t
      (fun j => (ht j).le) hd
    rw [he]
    simp only [facetDerivativePolynomial, MvPolynomial.eval_sum, MvPolynomial.eval_mul,
      MvPolynomial.eval_C]
    apply Finset.sum_congr rfl
    intro i hi
    rw [volumePolynomial_eval (kernelMeasure (D.normal i)) _ t (fun j => (ht j).le)]
    rw [fixedFacetWeight, hbase]
    let q : ℝ := (kernelMeasure (D.normal i)).real
      (↑(∑ j, t j • kernelBody (K j) (D.normal i) (v i) (hv i)) :
        Set (LinearMap.ker (D.normal i).toLinearMap))
    change (facetFrameFactor (D.normal i) (v i) (hv i) * q) *
        SupportGeometry.support (A : Set E) (D.normal i) =
      (facetFrameFactor (D.normal i) (v i) (hv i) *
        SupportGeometry.support (A : Set E) (D.normal i)) * q
    ring

/-- The genuine mixed-facet identity. The `(n+1)` factor is the exact factorial
normalization in the definition of mixed volume. -/
theorem mixedVolume_facet_identity {n : ℕ}
    (K : Fin n → ConvexBody E) (D : FixedFacets (fun j => (K j : Set E)))
    (h0 : ∀ j, (0 : E) ∈ K j) (hint : (0 : E) ∈ interior (∑ j, (K j : Set E)))
    (v : Fin D.count → E) (hv : ∀ i, D.normal i (v i) = 1) (A : ConvexBody E) :
    ((n + 1 : ℕ) : ℝ) * mixedVolume volume (Fin.cons A K) =
      ∑ i, facetFrameFactor (D.normal i) (v i) (hv i) *
        SupportGeometry.support (A : Set E) (D.normal i) *
        mixedVolume (kernelMeasure (D.normal i))
          (fun j => kernelBody (K j) (D.normal i) (v i) (hv i)) := by
  first
  | classical
    have hc := congrArg (fun p : MvPolynomial (Fin n) ℝ => p.coeff (squarefreeExponent n))
      (firstVariableCoefficient_eq_facetPolynomial K D h0 hint v hv A)
    simp only [firstVariableCoefficient_squarefree, facetDerivativePolynomial,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul] at hc
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    calc
      ((n + 1 : ℕ) : ℝ) * mixedVolume volume (Fin.cons A K) =
          (volumePolynomial volume (Fin.cons A K)).coeff (squarefreeExponent (n + 1)) /
            (n.factorial : ℝ) := by
        first
        | rw [mixedVolume, Nat.factorial_succ, Nat.cast_mul]
          field_simp [hn, hn1]
      _ = (∑ i, facetFrameFactor (D.normal i) (v i) (hv i) *
          SupportGeometry.support (A : Set E) (D.normal i) *
          (volumePolynomial (kernelMeasure (D.normal i))
            (fun j => kernelBody (K j) (D.normal i) (v i) (hv i))).coeff
              (squarefreeExponent n)) / (n.factorial : ℝ) := congrArg (fun x => x / _) hc
      _ = _ := by
        first
        | rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i hi
          unfold mixedVolume
          ring

/-- Monotonicity in the first argument, for a finite background facet family.
Nonnegativity is coefficientwise on the lower-dimensional volume polynomials. -/
theorem mixedVolume_mono_first_of_fixedFacets {n : ℕ}
    (K : Fin n → ConvexBody E) (D : FixedFacets (fun j => (K j : Set E)))
    (h0 : ∀ j, (0 : E) ∈ K j) (hint : (0 : E) ∈ interior (∑ j, (K j : Set E)))
    (v : Fin D.count → E) (hv : ∀ i, D.normal i (v i) = 1)
    (A B : ConvexBody E) (hAB : A ≤ B) :
    mixedVolume volume (Fin.cons A K) ≤ mixedVolume volume (Fin.cons B K) := by
  first
  | apply Iff.mp (mul_le_mul_iff_right₀ (by positivity : 0 < ((n + 1 : ℕ) : ℝ)))
    rw [mixedVolume_facet_identity K D h0 hint v hv A,
      mixedVolume_facet_identity K D h0 hint v hv B]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_right
    · apply mul_le_mul_of_nonneg_left _ (facetFrameFactor_nonneg _ _ _)
      exact SupportGeometry.support_le A.nonempty (D.normal i)
        (fun x hx => SupportGeometry.le_support B.isCompact (D.normal i) (hAB hx))
    · exact mixedVolume_nonnegative (kernelMeasure (D.normal i)) _

theorem mixedVolume_mono_first_of_finite_polytopes {n : ℕ}
    (K : Fin n → ConvexBody E) (hK : ∀ j, IsFiniteHull (K j : Set E))
    (h0 : ∀ j, (0 : E) ∈ K j) (hint : (0 : E) ∈ interior (∑ j, (K j : Set E)))
    (A B : ConvexBody E) (hAB : A ≤ B) :
    mixedVolume volume (Fin.cons A K) ≤ mixedVolume volume (Fin.cons B K) := by
  first
  | classical
    obtain ⟨D⟩ := exists_fixedFacets (fun j => (K j : Set E)) hK
      (fun j => (K j).nonempty) ⟨0, hint⟩
    choose v hv using fun i => LinearFrame.exists_unit_value (D.normal i) (D.normal_ne_zero i)
    exact mixedVolume_mono_first_of_fixedFacets K D h0 hint v hv A B hAB

end DiagonalVolumePolynomials.PolytopeGeometry
end -- closes the original EOF section from source line 18
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/mixed_facet_identity.lean -/

/- BEGIN SOURCE: volume_polynomials/polynomial_merge_coefficient.lean -/
section


@[expose] public section
set_option autoImplicit false
noncomputable section

/-!
# Squarefree coefficients when two variables are identified

Identifying a new variable with one old variable has exactly two preimages
over the squarefree exponent. The resulting coefficient identity supplies
the algebraic additivity step for actual mixed volume.
-/

open MvPolynomial
open scoped BigOperators

namespace DiagonalVolumePolynomials

theorem coeff_rename_two_preimages {σ τ : Type*}
    (f : σ → τ) (a b : σ →₀ ℕ) (e : τ →₀ ℕ) (hab : a ≠ b)
    (hfiber : ∀ u : σ →₀ ℕ, u.mapDomain f = e ↔ u = a ∨ u = b)
    (p : MvPolynomial σ ℝ) :
    (MvPolynomial.rename f p).coeff e = p.coeff a + p.coeff b := by
  first
  | classical
    induction p using MvPolynomial.induction_on' with
    | monomial u r =>
        simp only [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, hfiber]
        by_cases ha : u = a
        · subst u
          simp [hab]
        · by_cases hb : u = b
          · subst u
            simp [ha]
          · simp [ha, hb]
    | add p q hp hq =>
        simp only [map_add, MvPolynomial.coeff_add, hp, hq]
        ring

def mergeIndex {d : ℕ} (i : Fin d) : Fin (d + 1) → Fin d := Fin.cases i id

def oldSquarefreeLift (d : ℕ) : Fin (d + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons 0 (fun _ : Fin d => 1))

def newSquarefreeLift {d : ℕ} (i : Fin d) : Fin (d + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons 1 (fun j : Fin d => if j = i then 0 else 1))

@[simp] theorem oldSquarefreeLift_zero (d : ℕ) : oldSquarefreeLift d 0 = 0 := by
  first
  | simp [oldSquarefreeLift]

@[simp] theorem oldSquarefreeLift_succ {d : ℕ} (j : Fin d) :
    oldSquarefreeLift d j.succ = 1 := by simp [oldSquarefreeLift]

@[simp] theorem newSquarefreeLift_zero {d : ℕ} (i : Fin d) : newSquarefreeLift i 0 = 1 := by
  first
  | simp [newSquarefreeLift]

@[simp] theorem newSquarefreeLift_succ {d : ℕ} (i j : Fin d) :
    newSquarefreeLift i j.succ = if j = i then 0 else 1 := by simp [newSquarefreeLift]

theorem mapDomain_mergeIndex_apply {d : ℕ} (i j : Fin d) (u : Fin (d + 1) →₀ ℕ) :
    u.mapDomain (mergeIndex i) j = (if i = j then u 0 else 0) + u j.succ := by
  first
  | classical
    rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
      Fin.sum_univ_succ]
    simp [mergeIndex, Finsupp.single_apply, eq_comm]

theorem mergeIndex_squarefree_fiber {d : ℕ} (i : Fin d) (u : Fin (d + 1) →₀ ℕ) :
    u.mapDomain (mergeIndex i) = squarefreeExponent d ↔
      u = oldSquarefreeLift d ∨ u = newSquarefreeLift i := by
  first
  | constructor
    · intro h
      have hsum : u 0 + u i.succ = 1 := by
        first
        | have hi := congrArg (fun v : Fin d →₀ ℕ => v i) h
          rw [mapDomain_mergeIndex_apply, if_pos rfl, squarefreeExponent_apply] at hi
          exact hi
      have hothers (j : Fin d) (hj : j ≠ i) : u j.succ = 1 := by
        first
        | simpa only [mapDomain_mergeIndex_apply, if_neg (Ne.symm hj), zero_add,
            squarefreeExponent_apply] using congrArg (fun v : Fin d →₀ ℕ => v j) h
      have hcases : u 0 = 0 ∨ u 0 = 1 := by omega
      rcases hcases with hzero | hone
      · left
        ext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [oldSquarefreeLift_zero] using hzero
        · rw [oldSquarefreeLift_succ]
          by_cases hj : j = i
          · subst j
            omega
          · exact hothers j hj
      · right
        ext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [newSquarefreeLift_zero] using hone
        · rw [newSquarefreeLift_succ]
          by_cases hj : j = i
          · subst j
            rw [if_pos rfl]
            omega
          · rw [if_neg hj]
            exact hothers j hj
    · rintro (rfl | rfl)
      · ext j
        rw [mapDomain_mergeIndex_apply]
        simp
      · ext j
        rw [mapDomain_mergeIndex_apply]
        by_cases hij : i = j
        · subst j
          simp
        · simp [hij, Ne.symm hij]

theorem coeff_mergeIndex_squarefree {d : ℕ} (i : Fin d)
    (p : MvPolynomial (Fin (d + 1)) ℝ) :
    (MvPolynomial.rename (mergeIndex i) p).coeff (squarefreeExponent d) =
      p.coeff (oldSquarefreeLift d) + p.coeff (newSquarefreeLift i) := by
  first
  | apply coeff_rename_two_preimages _ _ _ _ _ (mergeIndex_squarefree_fiber i) p
    intro h
    have hz := congrArg (fun v : Fin (d + 1) →₀ ℕ => v 0) h
    have hzero : (0 : ℕ) = 1 := by
      first
      | simpa only [oldSquarefreeLift_zero, newSquarefreeLift_zero] using hz
    omega

theorem oldSquarefreeLift_eq_mapDomain (d : ℕ) :
    oldSquarefreeLift d = (squarefreeExponent d).mapDomain Fin.succ := by
  first
  | ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [oldSquarefreeLift_zero,
        Finsupp.mapDomain_of_notMem_range _ _ (by
          rintro ⟨i, hi⟩
          exact Fin.succ_ne_zero i hi)]
    · rw [oldSquarefreeLift_succ,
        Finsupp.mapDomain_apply_of_injective (Fin.succ_injective d), squarefreeExponent_apply]

def replaceIndex {d : ℕ} (i : Fin d) (j : Fin d) : Fin (d + 1) :=
  Equiv.swap 0 i.succ j.succ

theorem replaceIndex_injective {d : ℕ} (i : Fin d) : Function.Injective (replaceIndex i) :=
  (Equiv.swap 0 i.succ).injective.comp (Fin.succ_injective d)

@[simp] theorem replaceIndex_self {d : ℕ} (i : Fin d) : replaceIndex i i = 0 := by
  first
  | simp [replaceIndex]

theorem replaceIndex_of_ne {d : ℕ} {i j : Fin d} (hji : j ≠ i) :
    replaceIndex i j = j.succ := by
  first
  | simp [replaceIndex, Equiv.swap_apply_def, hji, Ne.symm hji, Fin.succ_inj]

theorem newSquarefreeLift_eq_mapDomain {d : ℕ} (i : Fin d) :
    newSquarefreeLift i = (squarefreeExponent d).mapDomain (replaceIndex i) := by
  first
  | ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [newSquarefreeLift_zero, ← replaceIndex_self i,
        Finsupp.mapDomain_apply_of_injective (replaceIndex_injective i),
        squarefreeExponent_apply]
    · rw [newSquarefreeLift_succ]
      by_cases hji : j = i
      · subst j
        rw [if_pos rfl]
        symm
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨j, hj⟩
        have h := congrArg (Equiv.swap 0 i.succ) hj
        simp only [replaceIndex, Equiv.swap_apply_self, Equiv.swap_apply_right] at h
        exact Fin.succ_ne_zero j h
      · rw [if_neg hji, ← replaceIndex_of_ne hji,
          Finsupp.mapDomain_apply_of_injective (replaceIndex_injective i),
          squarefreeExponent_apply]

end DiagonalVolumePolynomials
end -- closes the original EOF section from source line 9
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/polynomial_merge_coefficient.lean -/

/- BEGIN SOURCE: volume_polynomials/mixed_volume_multilinear.lean -/
section


@[expose] public section
set_option autoImplicit false
noncomputable section

/-!
# Additivity of actual mixed volume

Selecting a subtuple sets the unused variables to zero. Adding two bodies
identifies their two variables. The squarefree-coefficient calculation then
proves additivity directly from the full volume-polynomial theorem.
-/

open Set MeasureTheory Module MvPolynomial
open scoped BigOperators Pointwise

namespace DiagonalVolumePolynomials

def extendedWeights {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (t : Fin m → ℝ) (j : Fin n) : ℝ :=
  if h : j ∈ Set.range f then t ((Equiv.ofInjective f hf).symm ⟨j, h⟩) else 0

@[simp] theorem extendedWeights_apply {m n : ℕ} (f : Fin m → Fin n)
    (hf : Function.Injective f) (t : Fin m → ℝ) (i : Fin m) :
    extendedWeights f hf t (f i) = t i := by
  first
  | simp [extendedWeights, Equiv.ofInjective_symm_apply]

theorem extendedWeights_nonnegative {m n : ℕ} (f : Fin m → Fin n)
    (hf : Function.Injective f) (t : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ∀ j, 0 ≤ extendedWeights f hf t j := by
  first
  | intro j
    unfold extendedWeights
    split_ifs <;> first | exact ht _ | exact le_rfl

theorem eval_killCompl {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (t : Fin m → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval t (MvPolynomial.killCompl hf p) =
      MvPolynomial.eval (extendedWeights f hf t) p := by
  first
  | classical
    have h : (MvPolynomial.aeval t : MvPolynomial (Fin m) ℝ →ₐ[ℝ] ℝ).comp
        (MvPolynomial.killCompl hf) =
        MvPolynomial.aeval (extendedWeights f hf t) := by
      first
      | apply MvPolynomial.algHom_ext
        intro j
        simp only [AlgHom.comp_apply, MvPolynomial.killCompl, MvPolynomial.aeval_X]
        unfold extendedWeights
        split_ifs <;> simp only [MvPolynomial.aeval_X, map_zero]
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] using
      congrArg (fun q : MvPolynomial (Fin n) ℝ →ₐ[ℝ] ℝ => q p) h

/-- Continuity extends additive nonnegative scalar behavior to every
nonnegative real scalar. The extension to the real line is proved additive
from the positive/negative-part identity. -/
theorem continuous_nonnegative_additive (f : ℝ → ℝ) (hf : Continuous f)
    (hf0 : f 0 = 0)
    (hadd : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → f (r + s) = f r + f s)
    {r : ℝ} (hr : 0 ≤ r) : f r = r * f 1 := by
  first
  | have hparts (x : ℝ) : max x 0 - max (-x) 0 = x := by
      first
      | rcases le_total 0 x with hx | hx
        · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
        · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
          ring
    let g : ℝ →+ ℝ :=
      { toFun := fun x => f (max x 0) - f (max (-x) 0)
        map_zero' := by simp only [neg_zero, max_self, hf0, sub_self]
        map_add' := fun x y => by
          have hb : max (x + y) 0 + max (-x) 0 + max (-y) 0 =
              max x 0 + max y 0 + max (-(x + y)) 0 := by
            first
            | linarith [hparts x, hparts y, hparts (x + y)]
          have h := congrArg f hb
          rw [hadd _ _ (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _),
            hadd _ _ (le_max_right _ _) (le_max_right _ _),
            hadd _ _ (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _),
            hadd _ _ (le_max_right _ _) (le_max_right _ _)] at h
          linarith }
    have hg : Continuous g :=
      (hf.comp (continuous_id.max continuous_const)).sub
        (hf.comp (continuous_neg.max continuous_const))
    have h := map_real_smul g hg r (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at h
    change f (max r 0) - f (max (-r) 0) =
      r * (f (max 1 0) - f (max (-1) 0)) at h
    simpa only [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr),
      max_eq_left zero_le_one, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0),
      hf0, sub_zero] using h

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem sum_extendedWeights {m n : ℕ} (K : Fin n → ConvexBody E)
    (f : Fin m → Fin n) (hf : Function.Injective f) (t : Fin m → ℝ) :
    (∑ j, extendedWeights f hf t j • K j) = ∑ i, t i • K (f i) := by
  first
  | classical
    calc
      (∑ j, extendedWeights f hf t j • K j) =
          ∑ j ∈ Finset.univ.image f, extendedWeights f hf t j • K j := by
        first
        | symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj
          have hj' : j ∉ Set.range f := by
            first
            | rintro ⟨i, hi⟩
              exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
          simp only [extendedWeights, dif_neg hj', body_zero_smul]
      _ = ∑ i, extendedWeights f hf t (f i) • K (f i) :=
        Finset.sum_image (fun i _ j _ h => hf h)
      _ = ∑ i, t i • K (f i) := by simp only [extendedWeights_apply]

theorem volumePolynomial_subtuple {m n : ℕ} (K : Fin n → ConvexBody E)
    (f : Fin m → Fin n) (hf : Function.Injective f) :
    volumePolynomial μ (fun i => K (f i)) =
      MvPolynomial.killCompl hf (volumePolynomial μ K) := by
  first
  | apply volumePolynomial_eq_of_eval
    intro t ht
    rw [eval_killCompl f hf, volumePolynomial_eval μ K _
      (extendedWeights_nonnegative f hf t ht), sum_extendedWeights K f hf t]

def mergedTuple {d : ℕ} (i : Fin d) (K : Fin (d + 1) → ConvexBody E) :
    Fin d → ConvexBody E := Function.update (fun j => K j.succ) i (K 0 + K i.succ)

theorem sum_mergedTuple {d : ℕ} (i : Fin d) (K : Fin (d + 1) → ConvexBody E)
    (t : Fin d → ℝ) :
    (∑ j, t j • mergedTuple i K j) = ∑ j, t (mergeIndex i j) • K j := by
  first
  | classical
    rw [Fin.sum_univ_succ]
    change (∑ j, t j • mergedTuple i K j) = t i • K 0 + ∑ j, t j • K j.succ
    calc
      (∑ j, t j • mergedTuple i K j) =
          ∑ j, ((if j = i then t i • K 0 else 0) + t j • K j.succ) := by
        first
        | apply Finset.sum_congr rfl
          intro j _
          by_cases hji : j = i
          · subst j
            simp [mergedTuple, smul_add]
          · simp [mergedTuple, hji]
      _ = t i • K 0 + ∑ j, t j • K j.succ := by simp [Finset.sum_add_distrib]

theorem volumePolynomial_merge {d : ℕ} (i : Fin d) (K : Fin (d + 1) → ConvexBody E) :
    volumePolynomial μ (mergedTuple i K) =
      MvPolynomial.rename (mergeIndex i) (volumePolynomial μ K) := by
  first
  | apply volumePolynomial_eq_of_eval
    intro t ht
    rw [MvPolynomial.eval_rename]
    change MvPolynomial.eval (fun j => t (mergeIndex i j)) (volumePolynomial μ K) =
      μ.real (↑(∑ j, t j • mergedTuple i K j) : Set E)
    rw [volumePolynomial_eval μ K _
      (fun j => ht (mergeIndex i j)), sum_mergedTuple i K t]

/-- Additivity in every argument, proved for arbitrary compact convex bodies.
Together with nonnegative scalar homogeneity this is Minkowski multilinearity. -/
theorem mixedVolume_add {d : ℕ} (K : Fin d → ConvexBody E) (i : Fin d)
    (A B : ConvexBody E) :
    mixedVolume μ (Function.update K i (A + B)) =
      mixedVolume μ (Function.update K i A) + mixedVolume μ (Function.update K i B) := by
  first
  | classical
    let L : Fin (d + 1) → ConvexBody E := Fin.cons A (Function.update K i B)
    have hmerged : mergedTuple i L = Function.update K i (A + B) := by
      first
      | funext j
        by_cases hj : j = i
        · subst j
          simp only [mergedTuple, Function.update_self, L, Fin.cons_zero, Fin.cons_succ]
        · simp only [mergedTuple, Function.update_of_ne hj, L, Fin.cons_succ]
    have hold : (fun j : Fin d => L j.succ) = Function.update K i B := by
      first
      | funext j
        simp only [L, Fin.cons_succ]
    have hnew : (fun j : Fin d => L (replaceIndex i j)) = Function.update K i A := by
      first
      | funext j
        by_cases hj : j = i
        · subst j
          simp only [replaceIndex_self, L, Fin.cons_zero, Function.update_self]
        · rw [replaceIndex_of_ne hj]
          simp only [L, Fin.cons_succ, Function.update_of_ne hj]
    have hpoly := volumePolynomial_merge μ i L
    rw [hmerged] at hpoly
    have holdpoly := volumePolynomial_subtuple μ L Fin.succ (Fin.succ_injective d)
    rw [hold] at holdpoly
    have hnewpoly := volumePolynomial_subtuple μ L (replaceIndex i) (replaceIndex_injective i)
    rw [hnew] at hnewpoly
    have holdcoeff : (volumePolynomial μ L).coeff (oldSquarefreeLift d) =
        (volumePolynomial μ (Function.update K i B)).coeff (squarefreeExponent d) := by
      first
      | rw [holdpoly, MvPolynomial.coeff_killCompl, oldSquarefreeLift_eq_mapDomain]
    have hnewcoeff : (volumePolynomial μ L).coeff (newSquarefreeLift i) =
        (volumePolynomial μ (Function.update K i A)).coeff (squarefreeExponent d) := by
      first
      | rw [hnewpoly, MvPolynomial.coeff_killCompl, newSquarefreeLift_eq_mapDomain]
    simp only [mixedVolume, hpoly, coeff_mergeIndex_squarefree, holdcoeff, hnewcoeff]
    ring

theorem mixedVolume_zero_arg {d : ℕ} (K : Fin d → ConvexBody E) (i : Fin d) :
    mixedVolume μ (Function.update K i 0) = 0 := by
  first
  | have h := mixedVolume_add μ K i (0 : ConvexBody E) 0
    rw [zero_add] at h
    linarith

/-- Positive homogeneity in every argument, including scalar zero. -/
theorem mixedVolume_smul {d : ℕ} (K : Fin d → ConvexBody E) (i : Fin d)
    (A : ConvexBody E) {r : ℝ} (hr : 0 ≤ r) :
    mixedVolume μ (Function.update K i (r • A)) =
      r * mixedVolume μ (Function.update K i A) := by
  first
  | let f : ℝ → ℝ := fun t => mixedVolume μ (Function.update K i (t • A))
    have hf : Continuous f := by
      first
      | apply (continuous_mixedVolume μ d).comp
        apply continuous_pi
        intro j
        by_cases hji : j = i
        · subst j
          simpa only [Function.update_self, Pi.smul_def', id_eq] using
            (continuous_id.smul continuous_const : Continuous (fun r : ℝ => r • A))
        · simpa only [Function.update_of_ne hji] using
            (continuous_const : Continuous (fun _ : ℝ => K j))
    have hf0 : f 0 = 0 := by
      first
      | dsimp only [f]
        rw [body_zero_smul, mixedVolume_zero_arg]
    have hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → f (s + t) = f s + f t := by
      first
      | intro s t hs ht
        dsimp only [f]
        rw [body_add_smul A hs ht, mixedVolume_add]
    have h := continuous_nonnegative_additive f hf hf0 hadd hr
    simpa only [f, one_smul] using h

end Generic
end DiagonalVolumePolynomials
end -- closes the original EOF section from source line 9
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/mixed_volume_multilinear.lean -/

/- BEGIN SOURCE: volume_polynomials/mixed_volume_monotonicity.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Monotonicity of genuine mixed volume for arbitrary convex bodies

The finite-polytope first-variation formula is extended first by a positive
finite-simplex thickening, then by finite-hull approximation and continuity.
All reference bodies and approximations are constructed in the actual space.
-/

noncomputable section
open Set Filter MeasureTheory Module
open scoped BigOperators Pointwise Topology

namespace DiagonalVolumePolynomials

open PolytopeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_finiteHull_with_zero_interior :
    ∃ P : ConvexBody E, IsFiniteHull (P : Set E) ∧ (0 : E) ∈ interior (P : Set E) := by
  first
  | classical
    let b := Module.finBasis ℝ E
    let V : Set E := insert 0 (Set.range b)
    have hV : V.Finite := (Set.finite_range b).insert 0
    have hVne : V.Nonempty := ⟨0, Set.mem_insert _ _⟩
    let Q := finiteHullBody V hV hVne
    have hspan : affineSpan ℝ (Q : Set E) = ⊤ := by
      first
      | change affineSpan ℝ (convexHull ℝ (insert 0 (Set.range b))) = ⊤
        rw [affineSpan_convexHull, affineSpan_insert_zero, b.span_eq]
        ext x <;> rfl
    obtain ⟨q, hq⟩ := Q.convex.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
    refine ⟨translateBody (-q) Q,
      isFiniteHull_translateBody (finiteHullBody_isFiniteHull V hV hVne) (-q), ?_⟩
    rw [coe_translateBody, interior_vadd]
    exact ⟨q, hq, neg_add_cancel q⟩

section Measure

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem mixedVolume_mono_first_finite_background {n : ℕ}
    (K : Fin n → ConvexBody E) (hn : 0 < n)
    (hK : ∀ i, IsFiniteHull (K i : Set E))
    (A B : ConvexBody E) (hAB : A ≤ B) :
    mixedVolume μ (Fin.cons A K) ≤ mixedVolume μ (Fin.cons B K) := by
  first
  | classical
    letI : MeasureSpace E := ⟨μ⟩
    letI : Measure.IsAddHaarMeasure (volume : Measure E) := inferInstanceAs (Measure.IsAddHaarMeasure μ)
    choose p hp using fun i => (K i).nonempty
    let L : Fin n → ConvexBody E := fun i => translateBody (-p i) (K i)
    have hL0 : ∀ i, (0 : E) ∈ L i := fun i => zero_mem_translateBody_neg (hp i)
    have hLpoly : ∀ i, IsFiniteHull (L i : Set E) :=
      fun i => isFiniteHull_translateBody (hK i) (-p i)
    obtain ⟨P, hPpoly, hPint⟩ := exists_finiteHull_with_zero_interior (E := E)
    have hP0 : (0 : E) ∈ P := interior_subset hPint
    let Q : ℝ → Fin n → ConvexBody E := fun r i => L i + r • P
    have hQ0 (r : ℝ) (i : Fin n) : (0 : E) ∈ Q r i :=
      ⟨0, hL0 i, 0, ⟨0, hP0, by simp⟩, zero_add 0⟩
    have hQpoly (r : ℝ) (i : Fin n) : IsFiniteHull (Q r i : Set E) :=
      (hLpoly i).add (hPpoly.smul r)
    have hQint {r : ℝ} (hr : 0 < r) :
        (0 : E) ∈ interior (∑ i, (Q r i : Set E)) := by
      first
      | have hsmall : (0 : E) ∈ interior (r • (P : Set E)) := by
          rw [interior_smul₀ hr.ne']
          exact ⟨0, hPint, by simp⟩
        have hsub : r • (P : Set E) ⊆ (↑(∑ i, Q r i) : Set E) := by
          intro x hx
          apply body_le_sum_of_zero_mem (Q r) (hQ0 r) (⟨0, hn⟩ : Fin n)
          exact ⟨0, hL0 _, x, hx, zero_add x⟩
        simpa only [coe_sum_body] using interior_mono hsub hsmall
    have hmono : ∀ᶠ r : ℝ in 𝓝[>] 0,
        mixedVolume μ (Fin.cons A (Q r)) ≤ mixedVolume μ (Fin.cons B (Q r)) := by
      first
      | filter_upwards [self_mem_nhdsWithin] with r hr
        exact mixedVolume_mono_first_of_finite_polytopes (Q r) (hQpoly r)
          (hQ0 r) (hQint hr) A B hAB
    have hcont (C : ConvexBody E) :
        Continuous (fun r : ℝ => mixedVolume μ (Fin.cons C (Q r))) := by
      first
      | apply (continuous_mixedVolume μ (n + 1)).comp
        apply continuous_pi
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using (continuous_const : Continuous (fun _ : ℝ => C))
        · simp only [Fin.cons_succ, Q]
          fun_prop
    have hlim (C : ConvexBody E) :
        Tendsto (fun r : ℝ => mixedVolume μ (Fin.cons C (Q r)))
          (𝓝[>] 0) (𝓝 (mixedVolume μ (Fin.cons C L))) := by
      first
      | simpa only [Q, body_zero_smul, add_zero] using
          ((hcont C).tendsto 0).mono_left nhdsWithin_le_nhds
    have hL := le_of_tendsto_of_tendsto (hlim A) (hlim B) hmono
    have htranslate (C : ConvexBody E) :
        mixedVolume μ (Fin.cons C L) = mixedVolume μ (Fin.cons C K) := by
      first
      | have h := mixedVolume_translate μ (Fin.cons C K) (Fin.cons (0 : E) (fun i => -p i))
        have he : (fun i : Fin (n + 1) =>
            (translateBody ((Fin.cons (0 : E) (fun j : Fin n => -p j) :
                Fin (n + 1) → E) i)
              ((Fin.cons C K : Fin (n + 1) → ConvexBody E) i) : ConvexBody E)) =
            (Fin.cons C L : Fin (n + 1) → ConvexBody E) := by
          funext i
          refine Fin.cases ?_ (fun j => rfl) i
          simp only [Fin.cons_zero, translateBody_zero]
        rwa [he] at h
    simpa only [htranslate] using hL

/-- Monotonicity in a genuine argument of dimension-matched mixed volume.
There is no full-dimensional, polytope, smoothness, or centering restriction
on any of the bodies. The background is nonempty, as in every dimension at
least two. -/
theorem mixedVolume_mono_first {n : ℕ}
    (K : Fin n → ConvexBody E) (hn : 0 < n) (_hdim : finrank ℝ E = n + 1)
    (A B : ConvexBody E) (hAB : A ≤ B) :
    mixedVolume μ (Fin.cons A K) ≤ mixedVolume μ (Fin.cons B K) := by
  first
  | let S : Set (Fin n → ConvexBody E) :=
      {L | mixedVolume μ (Fin.cons A L) ≤ mixedVolume μ (Fin.cons B L)}
    have hcont (C : ConvexBody E) :
        Continuous (fun L : Fin n → ConvexBody E => mixedVolume μ (Fin.cons C L)) := by
      first
      | apply (continuous_mixedVolume μ (n + 1)).comp
        apply continuous_pi
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact continuous_const
        · exact continuous_apply j
    have hclosed : IsClosed S := isClosed_le (hcont A) (hcont B)
    have hsub : {L : Fin n → ConvexBody E | ∀ i, IsFiniteHull (L i : Set E)} ⊆ S := by
      first
      | intro L hL
        exact mixedVolume_mono_first_finite_background μ L hn hL A B hAB
    exact closure_minimal hsub hclosed (dense_finiteHullBodyTuples (E := E) n K)

/-- The dimension-matched monotonicity theorem also includes the one-dimensional
case, where there are no background bodies and mixed volume is ordinary Haar
length. -/
theorem mixedVolume_mono_first_all {n : ℕ}
    (K : Fin n → ConvexBody E) (hdim : finrank ℝ E = n + 1)
    (A B : ConvexBody E) (hAB : A ≤ B) :
    mixedVolume μ (Fin.cons A K) ≤ mixedVolume μ (Fin.cons B K) := by
  first
  | cases n with
    | zero =>
        have hcons (C : ConvexBody E) : Fin.cons C K = fun _ : Fin 1 => C := by
          first
          | funext i
            exact Fin.cases rfl (fun j => Fin.elim0 j) i
        rw [hcons A, hcons B, mixedVolume_diagonal μ hdim A,
          mixedVolume_diagonal μ hdim B]
        exact measureReal_mono hAB B.isCompact.measure_ne_top
    | succ n =>
        exact mixedVolume_mono_first μ K (Nat.succ_pos n) hdim A B hAB

end Measure
end DiagonalVolumePolynomials
end -- closes the original EOF section from source line 19
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/mixed_volume_monotonicity.lean -/

/- BEGIN SOURCE: volume_polynomials/mixed_volume_multilinear_map.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-! The actual mixed-volume functional as a multilinear map over `ℝ≥0`.
Mathlib's convex bodies form a module over this semiring, so no formal
differences of convex bodies and no negative dilations are introduced. -/

open MeasureTheory Module
open scoped NNReal BigOperators Pointwise

namespace DiagonalVolumePolynomials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

def mixedVolumeMultilinear (d : ℕ) :
    MultilinearMap ℝ≥0 (fun _ : Fin d => ConvexBody E) ℝ :=
  MultilinearMap.mk' (mixedVolume μ)
    (fun K i A B => mixedVolume_add μ K i A B)
    (fun K i r A => by
      first
      | change mixedVolume μ (Function.update K i ((r : ℝ) • A)) =
          (r : ℝ) * mixedVolume μ (Function.update K i A)
        exact mixedVolume_smul μ K i A r.coe_nonneg)

@[simp] theorem mixedVolumeMultilinear_apply {d : ℕ} (K : Fin d → ConvexBody E) :
    mixedVolumeMultilinear μ d K = mixedVolume μ K := rfl

theorem mixedVolume_independent_smul {d : ℕ} (K : Fin d → ConvexBody E)
    (r : Fin d → ℝ) (hr : ∀ i, 0 ≤ r i) :
    mixedVolume μ (fun i => r i • K i) = (∏ i, r i) * mixedVolume μ K := by
  first
  | let c : Fin d → ℝ≥0 := fun i => ⟨r i, hr i⟩
    have h := MultilinearMap.map_smul_univ (mixedVolumeMultilinear μ d) c K
    have hprod : ((∏ i, c i : ℝ≥0) : ℝ) = ∏ i, r i :=
      NNReal.coe_prod Finset.univ c
    change mixedVolume μ (fun i => r i • K i) =
      ((∏ i, c i : ℝ≥0) : ℝ) * mixedVolume μ K at h
    rw [hprod] at h
    exact h

theorem mixedVolume_add_all {d : ℕ} (K L : Fin d → ConvexBody E) :
    mixedVolume μ (fun i => K i + L i) =
      ∑ s : Finset (Fin d), mixedVolume μ (s.piecewise K L) := by
  first
  | have h := MultilinearMap.map_add_univ (mixedVolumeMultilinear μ d) K L
    change mixedVolume μ (K + L) =
      ∑ s : Finset (Fin d), mixedVolume μ (s.piecewise K L) at h
    have he : K + L = (fun i => K i + L i) := rfl
    rw [he] at h
    exact h

end DiagonalVolumePolynomials
end -- closes the original EOF section from source line 9
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/mixed_volume_multilinear_map.lean -/

/- BEGIN SOURCE: volume_polynomials/mixed_volume_order.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-! Coordinatewise monotonicity and strict positivity from a common
contained body. All inequalities concern the previously defined, actual
dimension-matched mixed volume. -/

open Set MeasureTheory Module
open scoped BigOperators Pointwise

namespace DiagonalVolumePolynomials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem mixedVolume_mono_update {n : ℕ} (hdim : finrank ℝ E = n + 1)
    (K : Fin (n + 1) → ConvexBody E) (i : Fin (n + 1))
    (A B : ConvexBody E) (hAB : A ≤ B) :
    mixedVolume μ (Function.update K i A) ≤ mixedVolume μ (Function.update K i B) := by
  first
  | letI : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hdim
    let e : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
    let L : Fin n → ConvexBody E := fun j => K (e j.succ)
    have htuple (C : ConvexBody E) :
        (fun j => (Function.update K i C) (e j)) = Fin.cons C L := by
      first
      | funext j
        cases j using Fin.cases with
        | zero => simp [e]
        | succ j =>
            have hne : e j.succ ≠ i := by
              first
              | intro heq
                have he0 : e 0 = i := by simp [e]
                have hzero := e.injective (heq.trans he0.symm)
                exact Fin.succ_ne_zero j hzero
            simp only [Function.update_of_ne hne, Fin.cons_succ, L]
    rw [← mixedVolume_reindex μ (Function.update K i A) e,
      ← mixedVolume_reindex μ (Function.update K i B) e, htuple A, htuple B]
    exact mixedVolume_mono_first_all μ L hdim A B hAB

theorem mixedVolume_mono_all {n : ℕ} (hdim : finrank ℝ E = n + 1)
    (K L : Fin (n + 1) → ConvexBody E) (hKL : ∀ i, K i ≤ L i) :
    mixedVolume μ K ≤ mixedVolume μ L := by
  first
  | classical
    have haux (s : Finset (Fin (n + 1))) :
        mixedVolume μ K ≤ mixedVolume μ (s.piecewise L K) := by
      first
      | induction s using Finset.induction_on with
        | empty => simp only [Finset.piecewise_empty, le_refl]
        | @insert i s hi ih =>
            have hold : Function.update (s.piecewise L K) i (K i) = s.piecewise L K := by
              first
              | ext j
                by_cases hji : j = i
                · subst j
                  simp [Finset.piecewise, hi]
                · simp [hji]
            have hnew : Function.update (s.piecewise L K) i (L i) =
                (insert i s).piecewise L K := by
              first
              | ext j
                by_cases hji : j = i
                · subst j
                  simp [Finset.piecewise]
                · simp [Finset.piecewise, hji]
            have hm := mixedVolume_mono_update μ hdim (s.piecewise L K) i (K i) (L i) (hKL i)
            rw [hold, hnew] at hm
            exact ih.trans hm
    simpa only [Finset.piecewise_univ] using haux Finset.univ

theorem mixedVolume_ge_common_body {n : ℕ} (hdim : finrank ℝ E = n + 1)
    (K : Fin (n + 1) → ConvexBody E) (S : ConvexBody E)
    (p : Fin (n + 1) → E) (hcontain : ∀ i, translateBody (p i) S ≤ K i) :
    μ.real (S : Set E) ≤ mixedVolume μ K := by
  first
  | have h := mixedVolume_mono_all μ hdim (fun i => translateBody (p i) S) K hcontain
    rwa [mixedVolume_translate, mixedVolume_diagonal μ hdim] at h

theorem mixedVolume_pos_of_common_body {n : ℕ} (hdim : finrank ℝ E = n + 1)
    (K : Fin (n + 1) → ConvexBody E) (S : ConvexBody E)
    (hS : 0 < μ.real (S : Set E))
    (p : Fin (n + 1) → E) (hcontain : ∀ i, translateBody (p i) S ≤ K i) :
    0 < mixedVolume μ K :=
  hS.trans_le (mixedVolume_ge_common_body μ hdim K S p hcontain)

end DiagonalVolumePolynomials
end -- closes the original EOF section from source line 9
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/mixed_volume_order.lean -/

/- BEGIN SOURCE: volume_polynomials/one_body.lean -/
section

@[expose] public section

/-!
# The complete one-body realization locus

This is the one-body branch of Theorem 1.1, for every positive dimension. It is
proved directly with Lebesgue volume and a dilated unit cube. No mixed-volume
existence theorem is assumed.
-/

noncomputable section

open Set MeasureTheory Finset
open scoped Pointwise BigOperators

namespace DiagonalVolumePolynomials

def oneIndex (d : ℕ) : MultiIndex 1 d :=
  ⟨fun _ => ⟨d, Nat.lt_succ_self d⟩, by simp⟩

theorem oneIndex_unique {d : ℕ} (α : MultiIndex 1 d) : α = oneIndex d := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simpa [oneIndex] using α.2

instance unique_oneIndex (d : ℕ) : Unique (MultiIndex 1 d) where
  default := oneIndex d
  uniq := oneIndex_unique

@[simp] theorem evaluate_oneVariable {d : ℕ} (c : Coefficients 1 d) (t : Fin 1 → ℝ) :
    evaluate c t = c (oneIndex d) * t 0 ^ d := by
  have hdefault : (default : MultiIndex 1 d) = oneIndex d := oneIndex_unique _
  simp only [evaluate, Fintype.sum_unique, hdefault, oneIndex, Fin.prod_univ_one]

@[simp] theorem sum_coefficients_oneVariable {d : ℕ} (c : Coefficients 1 d) :
    ∑ α, c α = c (oneIndex d) := by
  exact Fintype.sum_unique c

def unitCube (d : ℕ) : Body d where
  carrier := Set.Icc 0 1
  convex' := convex_Icc _ _
  isCompact' := isCompact_Icc
  nonempty' := ⟨0, le_rfl, by intro i; exact zero_le_one⟩

@[simp] theorem bodyVolume_unitCube (d : ℕ) : bodyVolume (unitCube d) = 1 := by
  have h : (0 : Space d) ≤ 1 := fun _ => zero_le_one
  change (volume (Set.Icc (0 : Space d) 1)).toReal = 1
  simpa using Real.volume_Icc_pi_toReal h

theorem exists_body_of_volume {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a) :
    ∃ K : Body d, bodyVolume K = a := by
  refine ⟨(a ^ (d : ℝ)⁻¹) • unitCube d, ?_⟩
  rw [bodyVolume_smul _ (Real.rpow_nonneg ha _), bodyVolume_unitCube, mul_one]
  exact Real.rpow_inv_natCast_pow ha hd.ne'

/-- Every nonnegative coefficient, including zero, is realized by one compact
convex body in every positive dimension. -/
theorem oneBody_realizable_iff {d : ℕ} (hd : 0 < d) (c : Coefficients 1 d) :
    c ∈ VolumeLocus 1 d ↔ 0 ≤ c (oneIndex d) := by
  constructor
  · rintro ⟨K, hK⟩
    simpa only [sum_coefficients_oneVariable] using hK.sum_coefficients_nonneg
  · intro hc
    obtain ⟨K, hK⟩ := exists_body_of_volume hd hc
    refine ⟨fun _ => K, fun t ht => ?_⟩
    simp only [volumeFunction, weightedSum, Fin.sum_univ_one, evaluate_oneVariable]
    rw [bodyVolume_smul _ (ht 0), hK, mul_comm]

theorem oneBody_realizable_iff_coefficients_nonneg {d : ℕ} (hd : 0 < d)
    (c : Coefficients 1 d) : c ∈ VolumeLocus 1 d ↔ ∀ α, 0 ≤ c α := by
  rw [oneBody_realizable_iff hd]
  exact ⟨fun h α => oneIndex_unique α ▸ h, fun h => h _⟩

end DiagonalVolumePolynomials
end -- closes the original EOF section from source line 15
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/one_body.lean -/

/- BEGIN SOURCE: volume_polynomials/trivariate_mixed_volume.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-! The exact ten-term cubic expansion of actual three-dimensional volume.
The factors three and six come from expanding the genuine multilinear map.
The planar seven-term specialization is a consequence of zero pure volumes. -/

open Set MeasureTheory Module
open scoped BigOperators Pointwise

namespace DiagonalVolumePolynomials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

def mixedVolume3 (A B C : ConvexBody E) : ℝ := mixedVolume μ ![A, B, C]

theorem mixedVolume3_swap_first (A B C : ConvexBody E) :
    mixedVolume3 μ B A C = mixedVolume3 μ A B C := by
  first
  | have h := mixedVolume_reindex μ (![A, B, C] : Fin 3 → ConvexBody E) (Equiv.swap 0 1)
    have heq : (fun i => (![A, B, C] : Fin 3 → ConvexBody E) ((Equiv.swap 0 1) i)) =
        ![B, A, C] := by
      funext i
      fin_cases i <;> simp [Equiv.swap_apply_def]
    simpa only [heq, mixedVolume3] using h

theorem mixedVolume3_swap_last (A B C : ConvexBody E) :
    mixedVolume3 μ A C B = mixedVolume3 μ A B C := by
  first
  | have h := mixedVolume_reindex μ (![A, B, C] : Fin 3 → ConvexBody E) (Equiv.swap 1 2)
    have heq : (fun i => (![A, B, C] : Fin 3 → ConvexBody E) ((Equiv.swap 1 2) i)) =
        ![A, C, B] := by
      funext i
      fin_cases i <;> simp [Equiv.swap_apply_def]
    simpa only [heq, mixedVolume3] using h

theorem mixedVolume3_cycle (A B C : ConvexBody E) :
    mixedVolume3 μ B C A = mixedVolume3 μ A B C := by
  first
  | rw [mixedVolume3_swap_last μ B A C, mixedVolume3_swap_first μ A B C]

theorem mixedVolume3_diagonal (hdim : finrank ℝ E = 3) (A : ConvexBody E) :
    mixedVolume3 μ A A A = μ.real (A : Set E) := by
  first
  | have heq : (![A, A, A] : Fin 3 → ConvexBody E) = fun _ => A := by
      funext i
      fin_cases i <;> rfl
    simpa only [mixedVolume3, heq] using mixedVolume_diagonal μ hdim A

def tripleTupleEquiv (ι : Type*) : (Fin 3 → ι) ≃ ι × (ι × ι) where
  toFun f := (f 0, f 1, f 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl

theorem sum_three_functions {ι : Type*} [Fintype ι] (f : (Fin 3 → ι) → ℝ) :
    (∑ p : Fin 3 → ι, f p) = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  first
  | classical
    calc
      _ = ∑ p : ι × (ι × ι), f ![p.1, p.2.1, p.2.2] :=
        Fintype.sum_equiv (tripleTupleEquiv ι) _ _ (fun p =>
          congrArg f ((tripleTupleEquiv ι).left_inv p).symm)
      _ = _ := by simp only [Fintype.sum_prod_type]

theorem mixedVolume_weighted_sum_expansion {n d : ℕ}
    (K : Fin n → ConvexBody E) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    mixedVolume μ (fun _ : Fin d => ∑ i, t i • K i) =
      ∑ p : Fin d → Fin n, (∏ j, t (p j)) * mixedVolume μ (fun j => K (p j)) := by
  first
  | have h := (mixedVolumeMultilinear μ d).map_sum (fun (_ : Fin d) (i : Fin n) => t i • K i)
    rw [mixedVolumeMultilinear_apply] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro p _
    exact mixedVolume_independent_smul μ (fun j => K (p j)) (fun j => t (p j)) (fun j => ht (p j))

theorem trivariate_volume_formula (hdim : finrank ℝ E = 3)
    (A B C : ConvexBody E) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    μ.real (a • A + b • B + c • C : Set E) =
      a ^ 3 * μ.real (A : Set E) + b ^ 3 * μ.real (B : Set E) + c ^ 3 * μ.real (C : Set E) +
      3 * a ^ 2 * b * mixedVolume3 μ A A B +
      3 * a ^ 2 * c * mixedVolume3 μ A A C +
      3 * a * b ^ 2 * mixedVolume3 μ B B A +
      3 * b ^ 2 * c * mixedVolume3 μ B B C +
      3 * a * c ^ 2 * mixedVolume3 μ C C A +
      3 * b * c ^ 2 * mixedVolume3 μ C C B +
      6 * a * b * c * mixedVolume3 μ A B C := by
  first
  | let K : Fin 3 → ConvexBody E := ![A, B, C]
    let t : Fin 3 → ℝ := ![a, b, c]
    have ht : ∀ i, 0 ≤ t i := by intro i; fin_cases i <;> assumption
    have h := mixedVolume_weighted_sum_expansion μ (d := 3) K t ht
    rw [mixedVolume_diagonal μ hdim] at h
    rw [sum_three_functions] at h
    have htuple (i j l : Fin 3) : (fun r => K (![i, j, l] r)) = ![K i, K j, K l] := by
      funext r
      fin_cases r <;> rfl
    simp only [Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, htuple] at h
    change μ.real (a • A + b • B + c • C : Set E) = _ at h
    have hAAA := mixedVolume3_diagonal μ hdim A
    have hBBB := mixedVolume3_diagonal μ hdim B
    have hCCC := mixedVolume3_diagonal μ hdim C
    have hABA := mixedVolume3_swap_last μ A A B
    have hBAA := (mixedVolume3_cycle μ A B A).trans hABA
    have hACA := mixedVolume3_swap_last μ A A C
    have hCAA := (mixedVolume3_cycle μ A C A).trans hACA
    have hBAB := mixedVolume3_swap_last μ B B A
    have hABB := (mixedVolume3_cycle μ B A B).trans hBAB
    have hBCB := mixedVolume3_swap_last μ B B C
    have hCBB := (mixedVolume3_cycle μ B C B).trans hBCB
    have hCAC := mixedVolume3_swap_last μ C C A
    have hACC := (mixedVolume3_cycle μ C A C).trans hCAC
    have hCBC := mixedVolume3_swap_last μ C C B
    have hBCC := (mixedVolume3_cycle μ C B C).trans hCBC
    have hACB := mixedVolume3_swap_last μ A B C
    have hBAC := mixedVolume3_swap_first μ A B C
    have hBCA := mixedVolume3_cycle μ A B C
    have hCAB : mixedVolume3 μ C A B = mixedVolume3 μ A B C :=
      (mixedVolume3_cycle μ B C A).trans hBCA
    have hCBA : mixedVolume3 μ C B A = mixedVolume3 μ A B C :=
      (mixedVolume3_swap_first μ B C A).trans hBCA
    change mixedVolume μ ![A, A, A] = μ.real (A : Set E) at hAAA
    dsimp only [mixedVolume3] at hBBB hCCC hABA hBAA hACA hCAA hBAB hABB hBCB hCBB
    dsimp only [mixedVolume3] at hCAC hACC hCBC hBCC hACB hBAC hBCA hCAB hCBA ⊢
    dsimp only [K, t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h
    simp only [Matrix.head_cons, Matrix.tail_cons] at h
    rw [hAAA, hBBB, hCCC, hABA, hBAA, hACA, hCAA, hBAB, hABB, hBCB, hCBB,
      hCAC, hACC, hCBC, hBCC, hACB, hBAC, hBCA, hCAB, hCBA] at h
    rw [h]
    ring

theorem trivariate_volume_formula_planar (hdim : finrank ℝ E = 3)
    (A B C : ConvexBody E) (hA : μ.real (A : Set E) = 0)
    (hB : μ.real (B : Set E) = 0) (hC : μ.real (C : Set E) = 0)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    μ.real (a • A + b • B + c • C : Set E) =
      3 * a ^ 2 * b * mixedVolume3 μ A A B +
      3 * a ^ 2 * c * mixedVolume3 μ A A C +
      3 * a * b ^ 2 * mixedVolume3 μ B B A +
      3 * b ^ 2 * c * mixedVolume3 μ B B C +
      3 * a * c ^ 2 * mixedVolume3 μ C C A +
      3 * b * c ^ 2 * mixedVolume3 μ C C B +
      6 * a * b * c * mixedVolume3 μ A B C := by
  first
  | simpa only [hA, hB, hC, mul_zero, zero_add] using
      trivariate_volume_formula μ hdim A B C ha hb hc

end DiagonalVolumePolynomials
end -- closes the original EOF section from source line 10
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/trivariate_mixed_volume.lean -/

/- BEGIN SOURCE: volume_polynomials/rational_elimination.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Executable elimination of rational linear inequalities

Fourier--Motzkin elimination is implemented by finite lists and rational
arithmetic. The correctness theorem quantifies over actual real solutions.
It includes inconsistent, empty, unbounded, and lower-dimensional systems;
no numerical tolerance or linear-programming oracle is used.
-/

open scoped BigOperators

namespace DiagonalVolumePolynomials.RationalElimination

/-- A closed rational halfspace in a coordinate space. -/
structure Inequality (n : ℕ) where
  coefficient : Fin n → ℚ
  bound : ℚ
  deriving DecidableEq

namespace Inequality

def value {n : ℕ} (p : Inequality n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (p.coefficient i : ℝ) * x i

def Holds {n : ℕ} (p : Inequality n) (x : Fin n → ℝ) : Prop :=
  p.value x ≤ (p.bound : ℝ)

def tail {n : ℕ} (p : Inequality (n + 1)) : Inequality n :=
  ⟨fun i => p.coefficient i.castSucc, p.bound⟩

def last {n : ℕ} (p : Inequality (n + 1)) : ℚ := p.coefficient (Fin.last n)

/-- Eliminate the last variable between a negative and a positive coefficient.
Both original inequalities are multiplied by nonnegative rational scalars. -/
def combine {n : ℕ} (l u : Inequality (n + 1)) : Inequality n :=
  ⟨fun i => u.last * l.coefficient i.castSucc - l.last * u.coefficient i.castSucc,
    u.last * l.bound - l.last * u.bound⟩

theorem value_snoc {n : ℕ} (p : Inequality (n + 1)) (x : Fin n → ℝ) (t : ℝ) :
    p.value (Fin.snoc x t) = p.tail.value x + (p.last : ℝ) * t := by
  first
  | simp only [value, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rfl

theorem combine_value {n : ℕ} (l u : Inequality (n + 1)) (x : Fin n → ℝ) :
    (combine l u).value x =
      (u.last : ℝ) * l.tail.value x - (l.last : ℝ) * u.tail.value x := by
  first
  | simp only [value, combine, tail, Rat.cast_sub, Rat.cast_mul, sub_mul,
      Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]

theorem holds_tail_of_zero {n : ℕ} (p : Inequality (n + 1))
    (hp : p.last = 0) (x : Fin n → ℝ) (t : ℝ) :
    p.Holds (Fin.snoc x t) ↔ p.tail.Holds x := by
  first
  | simp only [Holds, value_snoc, hp, Rat.cast_zero, zero_mul, add_zero, tail]

noncomputable def lower {n : ℕ} (p : Inequality (n + 1)) (x : Fin n → ℝ) : ℝ :=
  (p.tail.value x - (p.bound : ℝ)) / (-(p.last : ℝ))

noncomputable def upper {n : ℕ} (p : Inequality (n + 1)) (x : Fin n → ℝ) : ℝ :=
  ((p.bound : ℝ) - p.tail.value x) / (p.last : ℝ)

theorem holds_snoc_of_negative {n : ℕ} (p : Inequality (n + 1))
    (hp : p.last < 0) (x : Fin n → ℝ) (t : ℝ) :
    p.Holds (Fin.snoc x t) ↔ p.lower x ≤ t := by
  first
  | have hp' : (p.last : ℝ) < 0 := by exact_mod_cast hp
    rw [Holds, value_snoc, lower, div_le_iff₀ (neg_pos.mpr hp')]
    constructor <;> intro h <;> nlinarith only [h]

theorem holds_snoc_of_positive {n : ℕ} (p : Inequality (n + 1))
    (hp : 0 < p.last) (x : Fin n → ℝ) (t : ℝ) :
    p.Holds (Fin.snoc x t) ↔ t ≤ p.upper x := by
  first
  | have hp' : 0 < (p.last : ℝ) := by exact_mod_cast hp
    rw [Holds, value_snoc, upper, le_div_iff₀ hp']
    constructor <;> intro h <;> nlinarith only [h]

theorem holds_combine_iff {n : ℕ} (l u : Inequality (n + 1))
    (hl : l.last < 0) (hu : 0 < u.last) (x : Fin n → ℝ) :
    (combine l u).Holds x ↔ l.lower x ≤ u.upper x := by
  first
  | have hl' : (l.last : ℝ) < 0 := by exact_mod_cast hl
    have hu' : 0 < (u.last : ℝ) := by exact_mod_cast hu
    rw [Holds, combine_value, lower, upper,
      div_le_div_iff₀ (neg_pos.mpr hl') hu']
    simp only [combine, Rat.cast_sub, Rat.cast_mul]
    constructor <;> intro h <;> nlinarith only [h]

end Inequality

def Satisfies {n : ℕ} (S : List (Inequality n)) (x : Fin n → ℝ) : Prop :=
  ∀ p ∈ S, p.Holds x

/-- One elimination step. This definition has no noncomputable operations. -/
def eliminate {n : ℕ} (S : List (Inequality (n + 1))) : List (Inequality n) :=
  ((S.filter fun p => p.last = 0).map Inequality.tail) ++
    (S.filter fun p => p.last < 0).flatMap (fun l =>
      (S.filter fun p => 0 < p.last).map (Inequality.combine l))

theorem mem_zeroFilter {n : ℕ} (S : List (Inequality (n + 1))) (p : Inequality (n + 1)) :
    p ∈ S.filter (fun q => q.last = 0) ↔ p ∈ S ∧ p.last = 0 := by simp

theorem mem_negativeFilter {n : ℕ} (S : List (Inequality (n + 1)))
    (p : Inequality (n + 1)) :
    p ∈ S.filter (fun q => q.last < 0) ↔ p ∈ S ∧ p.last < 0 := by simp

theorem mem_positiveFilter {n : ℕ} (S : List (Inequality (n + 1)))
    (p : Inequality (n + 1)) :
    p ∈ S.filter (fun q => 0 < q.last) ↔ p ∈ S ∧ 0 < p.last := by simp

theorem satisfies_eliminate_iff {n : ℕ} (S : List (Inequality (n + 1)))
    (x : Fin n → ℝ) :
    Satisfies (eliminate S) x ↔
      (∀ p ∈ S, p.last = 0 → p.tail.Holds x) ∧
      (∀ l ∈ S, l.last < 0 → ∀ u ∈ S, 0 < u.last → (Inequality.combine l u).Holds x) := by
  first
  | constructor
    · intro h
      constructor
      · intro p hp hzero
        apply h
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨p, (mem_zeroFilter S p).mpr ⟨hp, hzero⟩, rfl⟩
      · intro l hl hneg u hu hpos
        apply h
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨l, (mem_negativeFilter S l).mpr ⟨hl, hneg⟩,
          List.mem_map.mpr ⟨u, (mem_positiveFilter S u).mpr ⟨hu, hpos⟩, rfl⟩⟩
    · rintro ⟨hz, hp⟩ p hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨hq, hzero⟩ := (mem_zeroFilter S q).mp hq
        exact hz q hq hzero
      · obtain ⟨l, hl, hmem⟩ := List.mem_flatMap.mp hmem
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨hl, hneg⟩ := (mem_negativeFilter S l).mp hl
        obtain ⟨hu, hpos⟩ := (mem_positiveFilter S u).mp hu
        exact hp l hl hneg u hu hpos

/-- A finite family of lower and upper real bounds has a common point exactly
when every lower bound is at most every upper bound. Empty families are allowed. -/
theorem exists_between_finite_bounds (L U : Finset ℝ)
    (h : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) :
    ∃ t : ℝ, (∀ l ∈ L, l ≤ t) ∧ ∀ u ∈ U, t ≤ u := by
  first
  | classical
    by_cases hL : L.Nonempty
    · refine ⟨L.max' hL, ?_, ?_⟩
      · intro l hl
        exact L.le_max' l hl
      · intro u hu
        exact L.max'_le hL u (fun l hl => h l hl u hu)
    · have hLe : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL
      by_cases hU : U.Nonempty
      · refine ⟨U.min' hU, ?_, ?_⟩
        · simp [hLe]
        · intro u hu
          exact U.min'_le u hu
      · have hUe : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
        exact ⟨0, by simp [hLe], by simp [hUe]⟩

/-- Exact Fourier--Motzkin correctness over the real numbers. -/
theorem eliminate_correct {n : ℕ} (S : List (Inequality (n + 1))) (x : Fin n → ℝ) :
    Satisfies (eliminate S) x ↔ ∃ t : ℝ, Satisfies S (Fin.snoc x t) := by
  first
  | classical
    rw [satisfies_eliminate_iff]
    constructor
    · rintro ⟨hz, hp⟩
      let L := ((S.filter fun p => p.last < 0).map (fun p => p.lower x)).toFinset
      let U := ((S.filter fun p => 0 < p.last).map (fun p => p.upper x)).toFinset
      have hlu : ∀ l ∈ L, ∀ u ∈ U, l ≤ u := by
        intro l hl u hu
        obtain ⟨p, hpS, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
        obtain ⟨q, hqS, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
        obtain ⟨hpS, hpneg⟩ := (mem_negativeFilter S p).mp hpS
        obtain ⟨hqS, hqpos⟩ := (mem_positiveFilter S q).mp hqS
        exact (Inequality.holds_combine_iff p q hpneg hqpos x).mp
          (hp p hpS hpneg q hqS hqpos)
      obtain ⟨t, htL, htU⟩ := exists_between_finite_bounds L U hlu
      refine ⟨t, fun p hpS => ?_⟩
      rcases lt_trichotomy p.last 0 with hneg | hzero | hpos
      · apply (p.holds_snoc_of_negative hneg x t).mpr
        exact htL _ (List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨p, (mem_negativeFilter S p).mpr ⟨hpS, hneg⟩, rfl⟩))
      · exact (p.holds_tail_of_zero hzero x t).mpr (hz p hpS hzero)
      · apply (p.holds_snoc_of_positive hpos x t).mpr
        exact htU _ (List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨p, (mem_positiveFilter S p).mpr ⟨hpS, hpos⟩, rfl⟩))
    · rintro ⟨t, ht⟩
      constructor
      · intro p hp hzero
        exact (p.holds_tail_of_zero hzero x t).mp (ht p hp)
      · intro l hl hneg u hu hpos
        apply (Inequality.holds_combine_iff l u hneg hpos x).mpr
        exact ((l.holds_snoc_of_negative hneg x t).mp (ht l hl)).trans
          ((u.holds_snoc_of_positive hpos x t).mp (ht u hu))

/-- Eliminate a prescribed suffix of variables. The number of operations is
finite for every input; exponential growth does not affect computability. -/
def eliminateSuffix (n : ℕ) : (m : ℕ) → List (Inequality (n + m)) → List (Inequality n)
  | 0, S => S
  | m + 1, S => eliminateSuffix n m (eliminate S)

theorem eliminateSuffix_correct (n m : ℕ) (S : List (Inequality (n + m)))
    (x : Fin n → ℝ) :
    Satisfies (eliminateSuffix n m S) x ↔
      ∃ w : Fin m → ℝ, Satisfies S (Fin.append x w) := by
  first
  | induction m with
    | zero =>
        simp only [eliminateSuffix]
        constructor
        · intro h
          exact ⟨Fin.elim0, by simpa using h⟩
        · rintro ⟨w, hw⟩
          have hw0 : w = Fin.elim0 := by funext i; exact Fin.elim0 i
          simpa only [hw0, Fin.append_elim0, Fin.cast_refl, Function.comp_id] using hw
    | succ m ih =>
        rw [eliminateSuffix, ih]
        constructor
        · rintro ⟨w, hw⟩
          obtain ⟨t, ht⟩ := (eliminate_correct S (Fin.append x w)).mp hw
          exact ⟨Fin.snoc w t, by simpa only [Fin.append_snoc] using ht⟩
        · rintro ⟨w, hw⟩
          refine ⟨Fin.init w, (eliminate_correct S (Fin.append x (Fin.init w))).mpr
            ⟨w (Fin.last m), ?_⟩⟩
          simpa only [← Fin.append_snoc, Fin.snoc_init_self] using hw

def eliminateAll : {n : ℕ} → List (Inequality n) → List (Inequality 0)
  | 0, S => S
  | n + 1, S => eliminateAll (eliminate S)

theorem eliminateAll_correct {n : ℕ} (S : List (Inequality n)) :
    Satisfies (eliminateAll S) Fin.elim0 ↔ ∃ x, Satisfies S x := by
  first
  | induction n with
    | zero =>
        constructor
        · intro h
          exact ⟨Fin.elim0, h⟩
        · rintro ⟨x, hx⟩
          have hx0 : x = Fin.elim0 := by funext i; exact Fin.elim0 i
          simpa only [hx0, eliminateAll] using hx
    | succ n ih =>
        rw [eliminateAll, ih]
        constructor
        · rintro ⟨x, hx⟩
          obtain ⟨t, ht⟩ := (eliminate_correct S x).mp hx
          exact ⟨Fin.snoc x t, ht⟩
        · rintro ⟨x, hx⟩
          exact ⟨Fin.init x, (eliminate_correct S (Fin.init x)).mpr
            ⟨x (Fin.last n), by simpa only [Fin.snoc_init_self] using hx⟩⟩

end DiagonalVolumePolynomials.RationalElimination
end -- closes the original EOF section from source line 12
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/rational_elimination.lean -/

/- BEGIN SOURCE: volume_polynomials/rational_polytope_representation.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Exact computable halfspaces for a finite rational convex hull

The algorithm writes the usual barycentric inequalities and eliminates the
barycentric variables with the proved rational Fourier--Motzkin algorithm.
Thus the output is a finite list of rational halfspaces whose real solution
set is exactly the convex hull, including empty and lower-dimensional hulls.
-/

open Set
open scoped BigOperators

namespace DiagonalVolumePolynomials.RationalElimination

theorem convexHull_range_finiteWeights {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (v : ι → E) :
    convexHull ℝ (range v) =
      {x | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • v i = x} := by
  first
  | classical
    apply Set.Subset.antisymm
    · apply convexHull_min
      · rintro x ⟨i, rfl⟩
        refine ⟨fun j => if j = i then 1 else 0, ?_, ?_, ?_⟩
        · intro j
          change 0 ≤ if j = i then (1 : ℝ) else 0
          split_ifs <;> norm_num
        · simp
        · simp
      · rintro x ⟨w, hw, hw1, rfl⟩ y ⟨z, hz, hz1, rfl⟩ a b ha hb hab
        refine ⟨fun i => a * w i + b * z i, ?_, ?_, ?_⟩
        · intro i
          exact add_nonneg (mul_nonneg ha (hw i)) (mul_nonneg hb (hz i))
        · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hz1, mul_one, hab]
        · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    · rintro x ⟨w, hw, hw1, hwx⟩
      exact mem_convexHull_of_exists_fintype w v hw hw1 (fun i => mem_range_self i) hwx

def negative {n : ℕ} (p : Inequality n) : Inequality n :=
  ⟨fun i => -p.coefficient i, -p.bound⟩

theorem negative_value {n : ℕ} (p : Inequality n) (x : Fin n → ℝ) :
    (negative p).value x = -p.value x := by
  first
  | simp [negative, Inequality.value, Finset.sum_neg_distrib]

def equality {n : ℕ} (a : Fin n → ℚ) (b : ℚ) : List (Inequality n) :=
  [⟨a, b⟩, negative ⟨a, b⟩]

theorem satisfies_equality {n : ℕ} (a : Fin n → ℚ) (b : ℚ) (x : Fin n → ℝ) :
    Satisfies (equality a b) x ↔ (∑ i, (a i : ℝ) * x i) = (b : ℝ) := by
  first
  | constructor
    · intro h
      have hu : (∑ i, (a i : ℝ) * x i) ≤ (b : ℝ) :=
        h (Inequality.mk a b) (by simp [equality])
      have hl := h (negative (Inequality.mk a b)) (by simp [equality])
      change (negative (Inequality.mk a b)).value x ≤
        ((negative (Inequality.mk a b)).bound : ℝ) at hl
      rw [negative_value] at hl
      have hl' : -(∑ i, (a i : ℝ) * x i) ≤ -(b : ℝ) := by
        simpa only [negative, Inequality.value, Rat.cast_neg] using hl
      exact le_antisymm hu (neg_le_neg_iff.mp hl')
    · intro h p hp
      have hp' : p = Inequality.mk a b ∨ p = negative (Inequality.mk a b) := by
        simpa [equality] using hp
      rcases hp' with rfl | rfl
      · exact h.le
      · change (negative (Inequality.mk a b)).value x ≤
          ((negative (Inequality.mk a b)).bound : ℝ)
        rw [negative_value]
        simpa only [negative, Inequality.value, Rat.cast_neg] using neg_le_neg h.ge

theorem satisfies_append {n : ℕ} (A B : List (Inequality n)) (x : Fin n → ℝ) :
    Satisfies (A ++ B) x ↔ Satisfies A x ∧ Satisfies B x := by
  first
  | constructor
    · intro h
      exact ⟨fun p hp => h p (List.mem_append.mpr (Or.inl hp)),
        fun p hp => h p (List.mem_append.mpr (Or.inr hp))⟩
    · rintro ⟨hA, hB⟩ p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hA p hp
      · exact hB p hp

theorem satisfies_ofFn {n m : ℕ} (p : Fin m → Inequality n) (x : Fin n → ℝ) :
    Satisfies (List.ofFn p) x ↔ ∀ j, (p j).Holds x := by
  first
  | simp [Satisfies, List.mem_ofFn]

theorem satisfies_flatten_ofFn {n m : ℕ} (p : Fin m → List (Inequality n))
    (x : Fin n → ℝ) :
    Satisfies (List.ofFn p).flatten x ↔ ∀ j, Satisfies (p j) x := by
  first
  | constructor
    · intro h j q hq
      exact h q (List.mem_flatten.mpr ⟨p j, List.mem_ofFn.mpr ⟨j, rfl⟩, hq⟩)
    · intro h q hq
      obtain ⟨L, hL, hqL⟩ := List.mem_flatten.mp hq
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hL
      exact h j q hqL

theorem value_append {n m : ℕ} (a : Fin n → ℚ) (b : Fin m → ℚ)
    (c : ℚ) (x : Fin n → ℝ) (w : Fin m → ℝ) :
    (Inequality.mk (Fin.append a b) c).value (Fin.append x w) =
      (∑ i, (a i : ℝ) * x i) + ∑ j, (b j : ℝ) * w j := by
  first
  | rw [Inequality.value, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

def nonnegativeConstraint (n : ℕ) {m : ℕ} (j : Fin m) : Inequality (n + m) :=
  ⟨Fin.append (fun _ => 0) (fun k => if k = j then -1 else 0), 0⟩

theorem nonnegativeConstraint_holds (n : ℕ) {m : ℕ} (j : Fin m)
    (x : Fin n → ℝ) (w : Fin m → ℝ) :
    (nonnegativeConstraint n j).Holds (Fin.append x w) ↔ 0 ≤ w j := by
  first
  | simp only [Inequality.Holds, nonnegativeConstraint, value_append]
    simp [apply_ite, ite_mul]

def barycentricSystem {n m : ℕ} (v : Fin m → Fin n → ℚ) : List (Inequality (n + m)) :=
  List.ofFn (nonnegativeConstraint n) ++
    equality (Fin.append (fun _ : Fin n => 0) (fun _ : Fin m => 1)) 1 ++
    (List.ofFn fun i : Fin n =>
      equality (Fin.append (fun k => if k = i then 1 else 0) (fun j => -v j i)) 0).flatten

theorem barycentricSystem_correct {n m : ℕ} (v : Fin m → Fin n → ℚ)
    (x : Fin n → ℝ) (w : Fin m → ℝ) :
    Satisfies (barycentricSystem v) (Fin.append x w) ↔
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
        ∑ j, w j • (fun i => (v j i : ℝ)) = x := by
  first
  | rw [barycentricSystem, satisfies_append, satisfies_append, satisfies_ofFn,
      satisfies_equality, satisfies_flatten_ofFn]
    simp only [nonnegativeConstraint_holds]
    have hsum : (∑ k : Fin (n + m),
        ((Fin.append (fun _ : Fin n => (0 : ℚ)) (fun _ : Fin m => 1)) k : ℝ) *
          Fin.append x w k) = ∑ j, w j := by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Rat.cast_zero, Rat.cast_one,
        zero_mul, one_mul, Finset.sum_const_zero, zero_add]
    rw [hsum]
    have hcoord : (∀ i : Fin n,
        Satisfies (equality (Fin.append (fun k => if k = i then 1 else 0)
          (fun j => -v j i)) 0) (Fin.append x w)) ↔
        ∑ j, w j • (fun i => (v j i : ℝ)) = x := by
      simp only [satisfies_equality]
      have heval : ∀ i : Fin n,
          (∑ k : Fin (n + m),
            ((Fin.append (fun k => if k = i then (1 : ℚ) else 0) (fun j => -v j i)) k : ℝ) *
              Fin.append x w k) = x i - ∑ j, (v j i : ℝ) * w j := by
        intro i
        rw [Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right, apply_ite, ite_mul,
          Finset.sum_neg_distrib, sub_eq_add_neg]
      simp only [heval, Rat.cast_zero, sub_eq_zero]
      constructor
      · intro h
        funext i
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using (h i).symm
      · intro h i
        have hi := congrFun h i
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi.symm
    rw [hcoord]
    simp only [Rat.cast_one, and_assoc]

/-- A finite executable rational halfspace representation of the hull. -/
def hullHalfspaces {n m : ℕ} (v : Fin m → Fin n → ℚ) : List (Inequality n) :=
  eliminateSuffix n m (barycentricSystem v)

/-- The computed halfspaces describe the literal real convex hull. -/
theorem hullHalfspaces_correct {n m : ℕ} (v : Fin m → Fin n → ℚ) (x : Fin n → ℝ) :
    Satisfies (hullHalfspaces v) x ↔
      x ∈ convexHull ℝ (range (fun j => fun i => (v j i : ℝ))) := by
  first
  | rw [hullHalfspaces, eliminateSuffix_correct, convexHull_range_finiteWeights]
    simp only [Set.mem_setOf_eq, barycentricSystem_correct]

end DiagonalVolumePolynomials.RationalElimination
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/rational_polytope_representation.lean -/

/- BEGIN SOURCE: volume_polynomials/rational_box_volume.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Certified rational volume approximation

Closed rational halfspaces are tested on the extremal vertices of rational
grid boxes. The inner and outer counts are rational bounds on actual Lebesgue
volume. Their difference tends to zero, including for empty or degenerate
polytopes, because a convex set has null frontier. Searching the decidable
rational gap test therefore gives a terminating executable approximation.
-/

open Set Filter Metric MeasureTheory
open scoped BigOperators Topology

namespace DiagonalVolumePolynomials.RationalElimination

namespace Inequality

def rationalValue {n : ℕ} (p : Inequality n) (x : Fin n → ℚ) : ℚ :=
  ∑ i, p.coefficient i * x i

theorem value_cast {n : ℕ} (p : Inequality n) (x : Fin n → ℚ) :
    p.value (fun i => (x i : ℝ)) = (p.rationalValue x : ℝ) := by
  first
  | simp [value, rationalValue]

theorem continuous_value {n : ℕ} (p : Inequality n) : Continuous p.value := by
  first
  | change Continuous (fun x : Fin n → ℝ => ∑ i, (p.coefficient i : ℝ) * x i)
    fun_prop

def upperCorner {n : ℕ} (p : Inequality n) (k : ℕ) (ν : Fin n → ℤ) : Fin n → ℚ :=
  fun i => if 0 ≤ p.coefficient i then ((ν i : ℚ) + 1) / (k + 1) else (ν i : ℚ) / (k + 1)

def lowerCorner {n : ℕ} (p : Inequality n) (k : ℕ) (ν : Fin n → ℤ) : Fin n → ℚ :=
  (negative p).upperCorner k ν

end Inequality

noncomputable abbrev cell {n : ℕ} (k : ℕ) (ν : Fin n → ℤ) : BoxIntegral.Box (Fin n) :=
  BoxIntegral.unitPartition.box (k + 1) ν

noncomputable def ambientBox (n R : ℕ) : BoxIntegral.Box (Fin n) :=
  ⟨fun _ => -((R : ℝ) + 1), fun _ => (R : ℝ) + 1,
    fun _ => by linarith [Nat.cast_nonneg (α := ℝ) R]⟩

theorem ambientBox_integral (n R : ℕ) : BoxIntegral.hasIntegralVertices (ambientBox n R) := by
  first
  | exact ⟨fun _ => -((R : ℤ) + 1), fun _ => (R : ℤ) + 1,
      fun _ => by simp [ambientBox], fun _ => by simp [ambientBox]⟩

/-- The explicit finite integer index set; no real-set membership is computed. -/
def gridIndices (n R k : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Ico (-((R : ℤ) + 1) * ((k : ℤ) + 1))
    (((R : ℤ) + 1) * ((k : ℤ) + 1)))

theorem mem_gridIndices_iff {n R k : ℕ} (ν : Fin n → ℤ) :
    ν ∈ gridIndices n R k ↔ cell k ν ≤ ambientBox n R := by
  first
  | have hk : 0 < (k : ℝ) + 1 := by positivity
    rw [gridIndices, Fintype.mem_piFinset, BoxIntegral.Box.le_iff_bounds]
    simp only [Finset.mem_Ico, Pi.le_def, ambientBox, cell,
      BoxIntegral.unitPartition.box_lower, BoxIntegral.unitPartition.box_upper, Nat.cast_add,
      Nat.cast_one]
    constructor
    · intro h
      constructor
      · intro i
        apply (le_div_iff₀ hk).mpr
        exact_mod_cast (h i).1
      · intro i
        apply (div_le_iff₀ hk).mpr
        exact_mod_cast (Int.add_one_le_iff.mpr (h i).2)
    · rintro ⟨hl, hu⟩ i
      constructor
      · exact_mod_cast (le_div_iff₀ hk).mp (hl i)
      · apply Int.add_one_le_iff.mp
        exact_mod_cast (div_le_iff₀ hk).mp (hu i)

theorem index_mem_gridIndices {n R k : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ ambientBox n R) :
    BoxIntegral.unitPartition.index (k + 1) x ∈ gridIndices n R k := by
  first
  | rw [mem_gridIndices_iff]
    exact BoxIntegral.unitPartition.mem_admissibleIndex_iff.mp
      (BoxIntegral.unitPartition.mem_admissibleIndex_of_mem_box (k + 1)
        (ambientBox_integral n R) hx)

theorem upperCorner_mem {n : ℕ} (p : Inequality n) (k : ℕ) (ν : Fin n → ℤ) :
    (fun i => (p.upperCorner k ν i : ℝ)) ∈ BoxIntegral.Box.Icc (cell k ν) := by
  first
  | have hk : 0 < (k : ℝ) + 1 := by positivity
    rw [BoxIntegral.Box.Icc_eq_pi]
    intro i _
    simp only [Inequality.upperCorner, cell, BoxIntegral.unitPartition.box_lower,
      BoxIntegral.unitPartition.box_upper, Set.mem_Icc, Nat.cast_add, Nat.cast_one]
    split_ifs <;> push_cast <;> constructor <;> first | rfl | gcongr <;> linarith

theorem lowerCorner_mem {n : ℕ} (p : Inequality n) (k : ℕ) (ν : Fin n → ℤ) :
    (fun i => (p.lowerCorner k ν i : ℝ)) ∈ BoxIntegral.Box.Icc (cell k ν) :=
  upperCorner_mem (negative p) k ν

theorem value_le_upperCorner {n : ℕ} (p : Inequality n) (k : ℕ) (ν : Fin n → ℤ)
    {x : Fin n → ℝ} (hx : x ∈ BoxIntegral.Box.Icc (cell k ν)) :
    p.value x ≤ (p.rationalValue (p.upperCorner k ν) : ℝ) := by
  first
  | rw [← p.value_cast]
    apply Finset.sum_le_sum
    intro i hi
    have hxi : (cell k ν).lower i ≤ x i ∧ x i ≤ (cell k ν).upper i :=
      ⟨hx.1 i, hx.2 i⟩
    by_cases ha : 0 ≤ p.coefficient i
    · have ha' : 0 ≤ (p.coefficient i : ℝ) := by exact_mod_cast ha
      simpa only [Inequality.upperCorner, if_pos ha, Rat.cast_div, Rat.cast_add,
        Rat.cast_intCast, Rat.cast_natCast, Rat.cast_one, cell,
        BoxIntegral.unitPartition.box_upper, Nat.cast_add, Nat.cast_one] using
        mul_le_mul_of_nonneg_left hxi.2 ha'
    · have ha' : (p.coefficient i : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge ha))
      simpa only [Inequality.upperCorner, if_neg ha, Rat.cast_div, Rat.cast_intCast,
        Rat.cast_natCast, Rat.cast_add, Rat.cast_one, cell,
        BoxIntegral.unitPartition.box_lower, Nat.cast_add, Nat.cast_one] using
        mul_le_mul_of_nonpos_left hxi.1 ha'

theorem lowerCorner_le_value {n : ℕ} (p : Inequality n) (k : ℕ) (ν : Fin n → ℤ)
    {x : Fin n → ℝ} (hx : x ∈ BoxIntegral.Box.Icc (cell k ν)) :
    (p.rationalValue (p.lowerCorner k ν) : ℝ) ≤ p.value x := by
  first
  | have h := value_le_upperCorner (negative p) k ν hx
    rw [← Inequality.value_cast, negative_value, negative_value] at h
    rw [← p.value_cast]
    exact neg_le_neg_iff.mp h

def solutionSet {n : ℕ} (S : List (Inequality n)) : Set (Fin n → ℝ) :=
  {x | Satisfies S x}

theorem isClosed_solutionSet {n : ℕ} (S : List (Inequality n)) :
    IsClosed (solutionSet S) := by
  first
  | have heq : solutionSet S =
        ⋂ p : Inequality n, ⋂ (_ : p ∈ S), {x | p.value x ≤ (p.bound : ℝ)} := by
      first
      | ext x
        simp only [solutionSet, Set.mem_setOf_eq, Satisfies, Inequality.Holds, Set.mem_iInter]
    rw [heq]
    exact isClosed_iInter fun p => isClosed_iInter fun _ : p ∈ S =>
      isClosed_le p.continuous_value (continuous_const : Continuous (fun _ : Fin n → ℝ => (p.bound : ℝ)))

theorem convex_solutionSet {n : ℕ} (S : List (Inequality n)) :
    Convex ℝ (solutionSet S) := by
  first
  | intro x hx y hy a b ha hb hab p hp
    have hpX := hx p hp
    have hpY := hy p hp
    have heq : p.value (a • x + b • y) = a * p.value x + b * p.value y := by
      first
      | simp only [Inequality.value, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
    change p.value (a • x + b • y) ≤ (p.bound : ℝ)
    rw [heq]
    calc
      _ ≤ a * (p.bound : ℝ) + b * (p.bound : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hpX ha) (mul_le_mul_of_nonneg_left hpY hb)
      _ = (p.bound : ℝ) := by rw [← add_mul, hab, one_mul]

def innerTest {n : ℕ} (S : List (Inequality n)) (k : ℕ) (ν : Fin n → ℤ) : Prop :=
  ∀ p ∈ S, p.rationalValue (p.upperCorner k ν) ≤ p.bound

def outerTest {n : ℕ} (S : List (Inequality n)) (k : ℕ) (ν : Fin n → ℤ) : Prop :=
  ∀ p ∈ S, p.rationalValue (p.lowerCorner k ν) ≤ p.bound

instance innerTest_decidable {n : ℕ} (S : List (Inequality n)) (k : ℕ) (ν : Fin n → ℤ) :
    Decidable (innerTest S k ν) := by unfold innerTest; infer_instance

instance outerTest_decidable {n : ℕ} (S : List (Inequality n)) (k : ℕ) (ν : Fin n → ℤ) :
    Decidable (outerTest S k ν) := by unfold outerTest; infer_instance

theorem innerTest_iff {n : ℕ} (S : List (Inequality n)) (k : ℕ) (ν : Fin n → ℤ) :
    innerTest S k ν ↔ BoxIntegral.Box.Icc (cell k ν) ⊆ solutionSet S := by
  first
  | constructor
    · intro h x hx p hp
      apply (value_le_upperCorner p k ν hx).trans
      exact_mod_cast h p hp
    · intro h p hp
      have hv := h (upperCorner_mem p k ν) p hp
      rw [Inequality.Holds, Inequality.value_cast] at hv
      exact_mod_cast hv

theorem outerTest_of_mem {n : ℕ} (S : List (Inequality n)) (k : ℕ) (ν : Fin n → ℤ)
    {x : Fin n → ℝ} (hx : x ∈ BoxIntegral.Box.Icc (cell k ν)) (hs : x ∈ solutionSet S) :
    outerTest S k ν := by
  first
  | intro p hp
    have h := (lowerCorner_le_value p k ν hx).trans (hs p hp)
    exact_mod_cast h

def innerIndices {n : ℕ} (S : List (Inequality n)) (R k : ℕ) : Finset (Fin n → ℤ) :=
  (gridIndices n R k).filter (innerTest S k)

def outerIndices {n : ℕ} (S : List (Inequality n)) (R k : ℕ) : Finset (Fin n → ℤ) :=
  (gridIndices n R k).filter (outerTest S k)

noncomputable def gridUnion {n : ℕ} (k : ℕ) (A : Finset (Fin n → ℤ)) : Set (Fin n → ℝ) :=
  ⋃ ν ∈ A, (cell k ν : Set (Fin n → ℝ))

theorem measurableSet_gridUnion {n : ℕ} (k : ℕ) (A : Finset (Fin n → ℤ)) :
    MeasurableSet (gridUnion k A) := by
  first
  | exact Finset.measurableSet_biUnion A (fun ν _ => (cell k ν).measurableSet_coe)

theorem mem_gridUnion_iff {n : ℕ} (k : ℕ) (A : Finset (Fin n → ℤ)) (x : Fin n → ℝ) :
    x ∈ gridUnion k A ↔ BoxIntegral.unitPartition.index (k + 1) x ∈ A := by
  first
  | simp only [gridUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨ν, hν, hx⟩
      have heq := BoxIntegral.unitPartition.mem_box_iff_index.mp hx
      rw [heq]
      exact hν
    · intro h
      exact ⟨_, h, BoxIntegral.unitPartition.mem_box_iff_index.mpr rfl⟩

theorem gridUnion_subset_ambient {n R k : ℕ} {A : Finset (Fin n → ℤ)}
    (hA : A ⊆ gridIndices n R k) : gridUnion k A ⊆ ambientBox n R := by
  first
  | intro x hx
    simp only [gridUnion, Set.mem_iUnion] at hx
    obtain ⟨ν, hν, hx⟩ := hx
    exact (mem_gridIndices_iff ν).mp (hA hν) hx

theorem volume_gridUnion {n : ℕ} (k : ℕ) (A : Finset (Fin n → ℤ)) :
    volume.real (gridUnion k A) = (A.card : ℝ) / ((k : ℝ) + 1) ^ n := by
  first
  | rw [gridUnion, measureReal_biUnion_finset
      (h := fun ν _ ↦ (cell k ν).isBounded.measure_lt_top.ne)]
    · simp [measureReal_def, cell, BoxIntegral.unitPartition.volume_box,
        div_eq_mul_inv, ENNReal.toReal_add]
    · intro ν hν ν' hν' hne
      exact BoxIntegral.unitPartition.disjoint.mp hne
    · intro ν hν
      exact (cell k ν).measurableSet_coe

def lowerVolume {n : ℕ} (S : List (Inequality n)) (R k : ℕ) : ℚ :=
  ((innerIndices S R k).card : ℚ) / ((k : ℚ) + 1) ^ n

def upperVolume {n : ℕ} (S : List (Inequality n)) (R k : ℕ) : ℚ :=
  ((outerIndices S R k).card : ℚ) / ((k : ℚ) + 1) ^ n

theorem lowerVolume_eq {n : ℕ} (S : List (Inequality n)) (R k : ℕ) :
    (lowerVolume S R k : ℝ) = volume.real (gridUnion k (innerIndices S R k)) := by
  first
  | rw [volume_gridUnion]
    simp [lowerVolume]

theorem upperVolume_eq {n : ℕ} (S : List (Inequality n)) (R k : ℕ) :
    (upperVolume S R k : ℝ) = volume.real (gridUnion k (outerIndices S R k)) := by
  first
  | rw [volume_gridUnion]
    simp [upperVolume]

theorem innerUnion_subset {n : ℕ} (S : List (Inequality n)) (R k : ℕ) :
    gridUnion k (innerIndices S R k) ⊆ solutionSet S := by
  first
  | intro x hx
    simp only [gridUnion, Set.mem_iUnion] at hx
    obtain ⟨ν, hν, hx⟩ := hx
    exact (innerTest_iff S k ν).mp (Finset.mem_filter.mp hν).2
      (BoxIntegral.Box.coe_subset_Icc hx)

theorem subset_outerUnion {n : ℕ} (S : List (Inequality n)) (R k : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) :
    solutionSet S ⊆ gridUnion k (outerIndices S R k) := by
  first
  | intro x hx
    rw [mem_gridUnion_iff]
    exact Finset.mem_filter.mpr ⟨index_mem_gridIndices (hbound hx),
      outerTest_of_mem S k _ (BoxIntegral.Box.coe_subset_Icc
        (BoxIntegral.unitPartition.mem_box_iff_index.mpr rfl)) hx⟩

theorem volume_bounds {n : ℕ} (S : List (Inequality n)) (R k : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) :
    (lowerVolume S R k : ℝ) ≤ volume.real (solutionSet S) ∧
      volume.real (solutionSet S) ≤ (upperVolume S R k : ℝ) := by
  first
  | rw [lowerVolume_eq, upperVolume_eq]
    constructor
    · exact measureReal_mono (innerUnion_subset S R k)
        ((ambientBox n R).isBounded.subset hbound).measure_lt_top.ne
    · exact measureReal_mono (subset_outerUnion S R k hbound)
        ((ambientBox n R).isBounded.subset
          (gridUnion_subset_ambient (Finset.filter_subset _ _))).measure_lt_top.ne

theorem eventually_mem_innerUnion {n : ℕ} (S : List (Inequality n)) (R : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) {x : Fin n → ℝ}
    (hx : x ∈ interior (solutionSet S)) :
    ∀ᶠ k in atTop, x ∈ gridUnion k (innerIndices S R k) := by
  first
  | obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hevent := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hε)
    filter_upwards [hevent] with k hk
    rw [mem_gridUnion_iff]
    refine Finset.mem_filter.mpr ⟨index_mem_gridIndices (hbound (interior_subset hx)), ?_⟩
    rw [innerTest_iff]
    intro y hy
    apply interior_subset (hball ?_)
    apply (dist_le_diam_of_mem (BoxIntegral.Box.isBounded_Icc _) hy
      (BoxIntegral.Box.coe_subset_Icc
        (BoxIntegral.unitPartition.mem_box_iff_index.mpr rfl))).trans_lt
    exact (BoxIntegral.unitPartition.diam_boxIcc (k + 1) _).trans_lt (by simpa using hk)

theorem lowerCorner_index_tendsto {n : ℕ} (p : Inequality n) (x : Fin n → ℝ) :
    Tendsto (fun k => fun i =>
      (p.lowerCorner k (BoxIntegral.unitPartition.index (k + 1) x) i : ℝ)) atTop (𝓝 x) := by
  first
  | apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
    refine ⟨N, fun k hk => ?_⟩
    apply (dist_le_diam_of_mem (BoxIntegral.Box.isBounded_Icc _) (lowerCorner_mem p k _)
      (BoxIntegral.Box.coe_subset_Icc
        (BoxIntegral.unitPartition.mem_box_iff_index.mpr rfl))).trans_lt
    exact (BoxIntegral.unitPartition.diam_boxIcc (k + 1) _).trans_lt (by simpa using hN k hk)

theorem eventually_notMem_outerUnion {n : ℕ} (S : List (Inequality n)) (R : ℕ)
    {x : Fin n → ℝ} (hx : x ∉ solutionSet S) :
    ∀ᶠ k in atTop, x ∉ gridUnion k (outerIndices S R k) := by
  first
  | obtain ⟨p, hp, hpx⟩ : ∃ p ∈ S, (p.bound : ℝ) < p.value x := by
      first
      | simpa only [solutionSet, Set.mem_setOf_eq, Satisfies, Inequality.Holds,
          not_forall, not_le, exists_prop] using hx
    have hevent := (p.continuous_value.tendsto x |>.comp (lowerCorner_index_tendsto p x)).eventually
      (lt_mem_nhds hpx)
    filter_upwards [hevent] with k hk hxk
    rw [mem_gridUnion_iff] at hxk
    have htest := (Finset.mem_filter.mp hxk).2 p hp
    dsimp only [Function.comp_def] at hk
    rw [Inequality.value_cast] at hk
    exact (not_lt_of_ge (by exact_mod_cast htest)) hk

theorem tendsto_volume_bounds {n : ℕ} (S : List (Inequality n)) (R : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) :
    Tendsto (fun k => (lowerVolume S R k : ℝ)) atTop (𝓝 (volume.real (solutionSet S))) ∧
    Tendsto (fun k => (upperVolume S R k : ℝ)) atTop (𝓝 (volume.real (solutionSet S))) := by
  first
  | have hfinite : volume (solutionSet S) ≠ ⊤ :=
      ((ambientBox n R).isBounded.subset hbound).measure_lt_top.ne
    have hnull := (convex_solutionSet S).addHaar_frontier volume
    have hae : ∀ᵐ x ∂volume, x ∉ frontier (solutionSet S) :=
      measure_eq_zero_iff_ae_notMem.mp hnull
    have hinner : Tendsto (fun k => volume (gridUnion k (innerIndices S R k)))
        atTop (𝓝 (volume (solutionSet S))) := by
      first
      | apply tendsto_measure_of_ae_tendsto_indicator atTop (isClosed_solutionSet S).measurableSet
          (fun k => measurableSet_gridUnion k _) (ambientBox n R).measurableSet_coe
          (ambientBox n R).isBounded.measure_lt_top.ne
        · exact Eventually.of_forall (fun k => gridUnion_subset_ambient (Finset.filter_subset _ _))
        · filter_upwards [hae] with x hx
          by_cases hxS : x ∈ solutionSet S
          · have hxi := (mem_interior_iff_notMem_frontier hxS).mpr hx
            filter_upwards [eventually_mem_innerUnion S R hbound hxi] with k hk
            exact iff_of_true hk hxS
          · exact Eventually.of_forall (fun k => iff_of_false
              (fun h => hxS (innerUnion_subset S R k h)) hxS)
    have houter : Tendsto (fun k => volume (gridUnion k (outerIndices S R k)))
        atTop (𝓝 (volume (solutionSet S))) := by
      first
      | apply tendsto_measure_of_ae_tendsto_indicator atTop (isClosed_solutionSet S).measurableSet
          (fun k => measurableSet_gridUnion k _) (ambientBox n R).measurableSet_coe
          (ambientBox n R).isBounded.measure_lt_top.ne
        · exact Eventually.of_forall (fun k => gridUnion_subset_ambient (Finset.filter_subset _ _))
        · filter_upwards [hae] with x hx
          by_cases hxS : x ∈ solutionSet S
          · exact Eventually.of_forall (fun k => iff_of_true (subset_outerUnion S R k hbound hxS) hxS)
          · filter_upwards [eventually_notMem_outerUnion S R hxS] with k hk
            exact iff_of_false hk hxS
    constructor
    · simpa only [Function.comp_def, lowerVolume_eq, measureReal_def] using
        (ENNReal.tendsto_toReal hfinite).comp hinner
    · simpa only [Function.comp_def, upperVolume_eq, measureReal_def] using
        (ENNReal.tendsto_toReal hfinite).comp houter

theorem exists_gap_lt {n : ℕ} (S : List (Inequality n)) (R : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) (ε : ℚ) (hε : 0 < ε) :
    ∃ k, upperVolume S R k - lowerVolume S R k < ε := by
  first
  | have he : 0 < (ε : ℝ) := by exact_mod_cast hε
    have h := (tendsto_volume_bounds S R hbound).2.sub (tendsto_volume_bounds S R hbound).1
    rw [sub_self] at h
    obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds he)).exists
    exact ⟨k, by exact_mod_cast hk⟩

/-- A terminating rational-arithmetic search, using only the proved existence
of an accepted index as its termination certificate. -/
def approximateVolume {n : ℕ} (S : List (Inequality n)) (R : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) (ε : ℚ) (hε : 0 < ε) : ℚ :=
  lowerVolume S R (Nat.find (exists_gap_lt S R hbound ε hε))

theorem approximateVolume_correct {n : ℕ} (S : List (Inequality n)) (R : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) (ε : ℚ) (hε : 0 < ε) :
    |(approximateVolume S R hbound ε hε : ℝ) - volume.real (solutionSet S)| < (ε : ℝ) := by
  first
  | let k := Nat.find (exists_gap_lt S R hbound ε hε)
    have hk := Nat.find_spec (exists_gap_lt S R hbound ε hε)
    have hb := volume_bounds S R k hbound
    have hg : (upperVolume S R k : ℝ) - (lowerVolume S R k : ℝ) < (ε : ℝ) := by
      first
      | exact_mod_cast hk
    change |(lowerVolume S R k : ℝ) - volume.real (solutionSet S)| < (ε : ℝ)
    rw [abs_of_nonpos (sub_nonpos.mpr hb.1)]
    linarith

end DiagonalVolumePolynomials.RationalElimination
end -- closes the original EOF section from source line 13
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/rational_box_volume.lean -/

/- BEGIN SOURCE: volume_polynomials/rational_interpolation.lean -/
section

@[expose] public section

set_option autoImplicit false

/-!
# Explicit rational extraction of every coefficient

Substitution `tᵢ = z^((d+2)^i)` sends distinct degree-`d` monomials to distinct
powers of `z`, all below `(d+2)^n`. Ordinary univariate Lagrange interpolation
at the positive integers then extracts every coefficient by a fixed rational
linear combination of volume evaluations. The larger sampling set avoids
any unproved multivariate interpolation theorem.
-/

open Finset Polynomial
open scoped BigOperators

namespace DiagonalVolumePolynomials

def coefficientCode {n d : ℕ} (α : MultiIndex n d) : ℕ :=
  Nat.ofDigits (d + 2) (List.ofFn fun i => (α.1 i : ℕ))

def interpolationSize (n d : ℕ) : ℕ := (d + 2) ^ n

theorem coefficientCode_lt {n d : ℕ} (α : MultiIndex n d) :
    coefficientCode α < interpolationSize n d := by
  first
  | have h := Nat.ofDigits_lt_base_pow_length (b := d + 2) (by omega)
      (l := List.ofFn fun i => (α.1 i : ℕ)) (by
        intro k hk
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
        exact (α.1 i).isLt.trans (by omega))
    simpa only [coefficientCode, interpolationSize, List.length_ofFn] using h

theorem coefficientCode_injective (n d : ℕ) :
    Function.Injective (coefficientCode (n := n) (d := d)) := by
  first
  | intro α β h
    have hlist := Nat.ofDigits_inj_of_len_eq (b := d + 2) (by omega)
      (by simp : (List.ofFn fun i => (α.1 i : ℕ)).length =
        (List.ofFn fun i => (β.1 i : ℕ)).length)
      (by
        intro k hk
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
        exact (α.1 i).isLt.trans (by omega))
      (by
        intro k hk
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
        exact (β.1 i).isLt.trans (by omega)) h
    have hfun := List.ofFn_injective hlist
    apply Subtype.ext
    funext i
    exact Fin.ext (congrFun hfun i)

theorem coefficientCode_eq_sum {n d : ℕ} (α : MultiIndex n d) :
    coefficientCode α = ∑ i : Fin n, (α.1 i : ℕ) * (d + 2) ^ (i : ℕ) := by
  first
  | have hmap : (List.ofFn fun i => (α.1 i : ℕ)).mapIdx
        (fun i a => a * (d + 2) ^ i) =
        List.ofFn (fun i : Fin n => (α.1 i : ℕ) * (d + 2) ^ (i : ℕ)) := by
      apply List.ext_getElem
      · simp
      · intro i hi hi'
        simp
    rw [coefficientCode, Nat.ofDigits_eq_sum_mapIdx, hmap, List.sum_ofFn]

def interpolationNode {n d : ℕ} (j : Fin (interpolationSize n d)) : ℚ :=
  (j.val : ℚ) + 1

def interpolationWeight {n d : ℕ} (j : Fin (interpolationSize n d)) (i : Fin n) : ℚ :=
  interpolationNode j ^ ((d + 2) ^ (i : ℕ))

/-- Coefficients of the product of the normalized linear factors
`(X-a)/(x-a)`. This recursion uses only executable rational arithmetic. -/
def lagrangeCoefficient (x : ℚ) : List ℚ → ℕ → ℚ
  | [], m => if m = 0 then 1 else 0
  | a :: l, 0 => (x - a)⁻¹ * (-(a * lagrangeCoefficient x l 0))
  | a :: l, m + 1 =>
      (x - a)⁻¹ * (lagrangeCoefficient x l m - a * lagrangeCoefficient x l (m + 1))

theorem lagrangeCoefficient_eq (x : ℚ) (l : List ℚ) (m : ℕ) :
    lagrangeCoefficient x l m =
      ((l.map (Lagrange.basisDivisor x)).prod).coeff m := by
  first
  | induction l generalizing m with
    | nil => simp [lagrangeCoefficient, Polynomial.coeff_one]
    | cons a l ih =>
        cases m with
        | zero =>
            simp only [lagrangeCoefficient, List.map_cons, List.prod_cons,
              Lagrange.basisDivisor, mul_assoc, sub_mul, Polynomial.coeff_C_mul,
              Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, zero_sub, ih]
        | succ m =>
            simp only [lagrangeCoefficient, List.map_cons, List.prod_cons,
              Lagrange.basisDivisor, mul_assoc, sub_mul, Polynomial.coeff_C_mul,
              Polynomial.coeff_sub, Polynomial.coeff_X_mul, ih]

/-- Every arithmetic entry is rational, with a finite, executable formula.
The definition does not call Mathlib's noncomputable polynomial operations. -/
def coefficientExtractionWeight {n d : ℕ} (α : MultiIndex n d)
    (j : Fin (interpolationSize n d)) : ℚ :=
  lagrangeCoefficient (interpolationNode j)
    (((List.finRange (interpolationSize n d)).filter (fun k => decide (k ≠ j))).map
      interpolationNode) (coefficientCode α)

/-- The executable recursion computes the exact Lagrange coefficient. -/
theorem coefficientExtractionWeight_eq {n d : ℕ} (α : MultiIndex n d)
    (j : Fin (interpolationSize n d)) :
    coefficientExtractionWeight α j =
      (Lagrange.basis Finset.univ (interpolationNode (n := n) (d := d)) j).coeff
        (coefficientCode α) := by
  first
  | let l := (List.finRange (interpolationSize n d)).filter (fun k => decide (k ≠ j))
    have hl : l.Nodup := (List.nodup_finRange _).filter _
    have hs : l.toFinset = (Finset.univ : Finset (Fin (interpolationSize n d))).erase j := by
      ext k
      simp [l, and_comm]
    unfold coefficientExtractionWeight
    rw [lagrangeCoefficient_eq]
    simp only [List.map_map]
    rw [← List.prod_toFinset _ hl, hs]
    rfl

theorem interpolationNode_pos {n d : ℕ} (j : Fin (interpolationSize n d)) :
    0 < interpolationNode j := by
  first
  | dsimp [interpolationNode]
    positivity

theorem interpolationWeight_pos {n d : ℕ} (j : Fin (interpolationSize n d)) (i : Fin n) :
    0 < interpolationWeight j i := pow_pos (interpolationNode_pos j) _

noncomputable def codedPolynomial {n d : ℕ} (c : Coefficients n d) : Polynomial ℝ :=
  ∑ α, Polynomial.monomial (coefficientCode α) (c α)

theorem codedPolynomial_coeff {n d : ℕ} (c : Coefficients n d) (α : MultiIndex n d) :
    (codedPolynomial c).coeff (coefficientCode α) = c α := by
  first
  | classical
    simp only [codedPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      (coefficientCode_injective n d).eq_iff]
    simp

theorem codedPolynomial_degree_lt {n d : ℕ} (c : Coefficients n d) :
    (codedPolynomial c).degree < interpolationSize n d := by
  first
  | classical
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [codedPolynomial, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro α _
    exact Polynomial.coeff_monomial_of_ne (c α)
      (ne_of_gt ((coefficientCode_lt α).trans_le hm))

theorem codedPolynomial_eval {n d : ℕ} (c : Coefficients n d) (z : ℝ) :
    (codedPolynomial c).eval z = evaluate c (fun i => z ^ ((d + 2) ^ (i : ℕ))) := by
  first
  | classical
    simp only [codedPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial, evaluate]
    apply Finset.sum_congr rfl
    intro α _
    rw [coefficientCode_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul, Nat.mul_comm]

theorem map_rational_lagrange_basis {n d : ℕ}
    (j : Fin (interpolationSize n d)) :
    Polynomial.map (algebraMap ℚ ℝ)
      (Lagrange.basis Finset.univ (interpolationNode (n := n) (d := d)) j) =
      Lagrange.basis Finset.univ (fun k : Fin (interpolationSize n d) =>
        (interpolationNode k : ℝ)) j := by
  first
  | classical
    simp [Lagrange.basis, Lagrange.basisDivisor, Polynomial.map_prod,
      Polynomial.map_mul, Polynomial.map_sub]

/-- Exact coefficient recovery from a fixed finite list of strictly positive
integer weight vectors. There is no coefficient omission or bounded parameter
restriction in this statement. -/
theorem coefficient_eq_rational_samples {n d : ℕ} (c : Coefficients n d)
    (α : MultiIndex n d) :
    c α = ∑ j : Fin (interpolationSize n d),
      (coefficientExtractionWeight α j : ℝ) *
        evaluate c (fun i => (interpolationWeight j i : ℝ)) := by
  first
  | classical
    have hnode : Set.InjOn (fun j : Fin (interpolationSize n d) =>
        (interpolationNode j : ℝ))
        (↑(Finset.univ : Finset (Fin (interpolationSize n d))) : Set _) := by
      intro i _ j _ hij
      apply Fin.ext
      have hrat : interpolationNode i = interpolationNode j := Rat.cast_injective hij
      have hval : (i.val : ℚ) = (j.val : ℚ) := add_right_cancel hrat
      exact Nat.cast_injective hval
    have hdeg : (codedPolynomial c).degree <
        (Finset.univ : Finset (Fin (interpolationSize n d))).card := by
      simpa using codedPolynomial_degree_lt c
    have hp := Lagrange.eq_interpolate (f := codedPolynomial c) hnode hdeg
    have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff (coefficientCode α)) hp
    rw [codedPolynomial_coeff, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff
    refine hcoeff.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Polynomial.coeff_C_mul, codedPolynomial_eval]
    have hw : (Lagrange.basis Finset.univ
        (fun k : Fin (interpolationSize n d) => (interpolationNode k : ℝ)) j).coeff
          (coefficientCode α) = (coefficientExtractionWeight α j : ℝ) := by
      rw [← map_rational_lagrange_basis, Polynomial.coeff_map]
      exact congrArg (fun q : ℚ => (q : ℝ)) (coefficientExtractionWeight_eq α j).symm
    rw [hw, mul_comm]
    simp only [interpolationWeight, Rat.cast_pow]

def coefficientExtractionBound (n d : ℕ) : ℚ :=
  ∑ α : MultiIndex n d, ∑ j : Fin (interpolationSize n d),
    |coefficientExtractionWeight α j|

theorem coefficientExtractionBound_nonneg (n d : ℕ) :
    0 ≤ coefficientExtractionBound n d :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

/-- The interpolation formula supplies an explicit rational modulus for
coefficient error from uniformly bounded sample-evaluation errors. -/
theorem abs_coefficient_sub_le_of_samples {n d : ℕ} (c c' : Coefficients n d)
    {η : ℝ} (hη : 0 ≤ η)
    (hsample : ∀ j : Fin (interpolationSize n d),
      |evaluate c (fun i => (interpolationWeight j i : ℝ)) -
        evaluate c' (fun i => (interpolationWeight j i : ℝ))| ≤ η)
    (α : MultiIndex n d) :
    |c α - c' α| ≤ (coefficientExtractionBound n d : ℝ) * η := by
  first
  | classical
    rw [coefficient_eq_rational_samples c α, coefficient_eq_rational_samples c' α,
      ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j : Fin (interpolationSize n d),
          |(coefficientExtractionWeight α j : ℝ)| * η := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (hsample j) (abs_nonneg _)
      _ = (∑ j : Fin (interpolationSize n d),
          |(coefficientExtractionWeight α j : ℝ)|) * η := (Finset.sum_mul _ _ _).symm
      _ ≤ (coefficientExtractionBound n d : ℝ) * η := by
        apply mul_le_mul_of_nonneg_right _ hη
        simp only [coefficientExtractionBound, Rat.cast_sum, Rat.cast_abs]
        exact Finset.single_le_sum
          (fun β _ => Finset.sum_nonneg (fun j _ =>
            abs_nonneg (coefficientExtractionWeight β j : ℝ)))
          (Finset.mem_univ α)

end DiagonalVolumePolynomials
end -- closes the original EOF section from source line 12
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/rational_interpolation.lean -/

/- BEGIN SOURCE: volume_polynomials/rational_hull_sampling.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Executable samples for rational vertex lists

All lists used in the algorithm have explicit order. In particular no
noncomputable conversion from a finset to a list is used. Actual finite
Minkowski sums are represented by all finite choices of one listed vertex
from each summand; their volume samples are computed with the certified
box-counting search.
-/

open Set Finset MeasureTheory
open scoped Pointwise BigOperators

namespace DiagonalVolumePolynomials.RationalHulls

abbrev RationalPoint (d : ℕ) := Fin d → ℚ

def realPoint {d : ℕ} (x : RationalPoint d) : Space d := fun i => (x i : ℝ)

theorem realPoint_zero (d : ℕ) : realPoint (0 : RationalPoint d) = (0 : Space d) := by
  first
  | funext i
    change ((0 : ℚ) : ℝ) = 0
    exact Rat.cast_zero

def vertices {d : ℕ} (L : List (RationalPoint d)) : Set (Space d) :=
  realPoint '' {x | x ∈ L}

def hull {d : ℕ} (L : List (RationalPoint d)) : Set (Space d) := convexHull ℝ (vertices L)

theorem vertices_finite {d : ℕ} (L : List (RationalPoint d)) : (vertices L).Finite := by
  first
  | simpa only [vertices, List.coe_toFinset] using L.toFinset.finite_toSet.image realPoint

theorem vertices_eq_range {d : ℕ} (L : List (RationalPoint d)) :
    vertices L = range (fun i : Fin L.length => realPoint (L.get i)) := by
  first
  | ext x
    simp only [vertices, Set.mem_image, Set.mem_setOf_eq, List.mem_iff_get, Set.mem_range]
    constructor
    · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨L.get i, ⟨i, rfl⟩, rfl⟩

noncomputable def body {d : ℕ} (L : List (RationalPoint d)) (hL : 0 ∈ L) : Body d where
  carrier := hull L
  convex' := convex_convexHull ℝ _
  isCompact' := (vertices_finite L).isCompact_convexHull ℝ
  nonempty' := ⟨(0 : Space d),
    subset_convexHull ℝ _ ⟨(0 : RationalPoint d), hL, realPoint_zero d⟩⟩

theorem zero_mem_body {d : ℕ} (L : List (RationalPoint d)) (hL : 0 ∈ L) :
    (0 : Space d) ∈ body L hL :=
  subset_convexHull ℝ _ ⟨(0 : RationalPoint d), hL, realPoint_zero d⟩

theorem body_subset_box {d : ℕ} (L : List (RationalPoint d)) (hL : 0 ∈ L)
    (R : ℚ) (hbox : ∀ v ∈ L, ∀ i, |v i| ≤ R) :
    (body L hL : Set (Space d)) ⊆ Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ)) := by
  first
  | apply convexHull_min _ (convex_Icc _ _)
    rintro x ⟨v, hv, rfl⟩
    constructor
    · intro i
      have h := (abs_le.mp (hbox v hv i)).1
      change -(R : ℝ) ≤ (v i : ℝ)
      exact_mod_cast h
    · intro i
      have h := (abs_le.mp (hbox v hv i)).2
      change (v i : ℝ) ≤ (R : ℝ)
      exact_mod_cast h

def radiusBound {d : ℕ} (L : List (RationalPoint d)) : ℚ :=
  (L.map (fun v => ∑ i, |v i|)).sum

def integerRadius {d : ℕ} (L : List (RationalPoint d)) : ℕ := ⌈radiusBound L⌉₊

theorem abs_le_radiusBound {d : ℕ} (L : List (RationalPoint d))
    {v : RationalPoint d} (hv : v ∈ L) (i : Fin d) : |v i| ≤ radiusBound L := by
  first
  | apply (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)).trans
    exact List.single_le_sum (by
      intro q hq
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
      exact Finset.sum_nonneg (fun j _ => abs_nonneg (w j))) _ (List.mem_map.mpr ⟨v, hv, rfl⟩)

theorem hull_subset_ambient {d : ℕ} (L : List (RationalPoint d)) :
    hull L ⊆ RationalElimination.ambientBox d (integerRadius L) := by
  first
  | have hclosed : hull L ⊆ Icc (fun _ : Fin d => -(integerRadius L : ℝ))
        (fun _ => (integerRadius L : ℝ)) := by
      apply convexHull_min _ (convex_Icc _ _)
      rintro x ⟨v, hv, rfl⟩
      have hcoord (i : Fin d) : |realPoint v i| ≤ (integerRadius L : ℝ) := by
        have h := (abs_le_radiusBound L hv i).trans (Nat.le_ceil (radiusBound L))
        change |(v i : ℝ)| ≤ (integerRadius L : ℝ)
        rw [← Rat.cast_abs]
        exact_mod_cast h
      exact ⟨fun i => (abs_le.mp (hcoord i)).1, fun i => (abs_le.mp (hcoord i)).2⟩
    intro x hx i
    have h := hclosed hx
    exact ⟨by change -((integerRadius L : ℝ) + 1) < x i; linarith [h.1 i],
      by change x i ≤ (integerRadius L : ℝ) + 1; linarith [h.2 i]⟩

theorem halfspaces_solution_eq_hull {d : ℕ} (L : List (RationalPoint d)) :
    RationalElimination.solutionSet (RationalElimination.hullHalfspaces L.get) = hull L := by
  first
  | ext x
    rw [RationalElimination.solutionSet, Set.mem_setOf_eq,
      RationalElimination.hullHalfspaces_correct, hull, vertices_eq_range]
    rfl

/-- The radius and every halfspace are computed from the given finite list. -/
def approximateHullVolume {d : ℕ} (L : List (RationalPoint d)) (ε : ℚ) (hε : 0 < ε) : ℚ :=
  RationalElimination.approximateVolume (RationalElimination.hullHalfspaces L.get)
    (integerRadius L) (by rw [halfspaces_solution_eq_hull]; exact hull_subset_ambient L) ε hε

theorem approximateHullVolume_correct {d : ℕ} (L : List (RationalPoint d))
    (ε : ℚ) (hε : 0 < ε) :
    |(approximateHullVolume L ε hε : ℝ) - volume.real (hull L)| < (ε : ℝ) := by
  first
  | unfold approximateHullVolume
    simpa only [halfspaces_solution_eq_hull] using
      RationalElimination.approximateVolume_correct
        (RationalElimination.hullHalfspaces L.get) (integerRadius L)
        (by rw [halfspaces_solution_eq_hull]; exact hull_subset_ambient L) ε hε

/-- Ordered finite Cartesian products. -/
def selections {α : Type*} : {n : ℕ} → (Fin n → List α) → List (Fin n → α)
  | 0, _ => [Fin.elim0]
  | n + 1, L => (L 0).flatMap (fun a => (selections (Fin.tail L)).map (Fin.cons a))

theorem mem_selections {α : Type*} {n : ℕ} (L : Fin n → List α) (f : Fin n → α) :
    f ∈ selections L ↔ ∀ i, f i ∈ L i := by
  first
  | induction n with
    | zero =>
        simp only [selections, List.mem_singleton]
        constructor
        · intro _ i
          exact Fin.elim0 i
        · intro _
          funext i
          exact Fin.elim0 i
    | succ n ih =>
        simp only [selections, List.mem_flatMap, List.mem_map]
        constructor
        · rintro ⟨a, ha, g, hg, rfl⟩ i
          cases i using Fin.cases with
          | zero => exact ha
          | succ i => exact (ih (Fin.tail L) g).mp hg i
        · intro h
          exact ⟨f 0, h 0, Fin.tail f, (ih (Fin.tail L) (Fin.tail f)).mpr (fun i => h i.succ),
            Fin.cons_self_tail f⟩

def weightedVertices {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (t : Fin n → ℚ) : List (RationalPoint d) :=
  (selections L).map (fun f => ∑ i, t i • f i)

theorem mem_weightedVertices {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (t : Fin n → ℚ) (v : RationalPoint d) :
    v ∈ weightedVertices L t ↔ ∃ f : Fin n → RationalPoint d,
      (∀ i, f i ∈ L i) ∧ ∑ i, t i • f i = v := by
  first
  | simp only [weightedVertices, List.mem_map, mem_selections]

theorem zero_mem_weightedVertices {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (hL : ∀ i, 0 ∈ L i) (t : Fin n → ℚ) : 0 ∈ weightedVertices L t := by
  first
  | exact Iff.mpr (mem_weightedVertices L t 0) ⟨fun _ => 0, hL, by simp⟩

theorem vertices_weightedVertices {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (t : Fin n → ℚ) :
    vertices (weightedVertices L t) = ∑ i, (t i : ℝ) • vertices (L i) := by
  first
  | classical
    ext x
    rw [Set.mem_fintype_sum]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨f, hf, rfl⟩ := Iff.mp (mem_weightedVertices L t v) hv
      refine ⟨fun i => (t i : ℝ) • realPoint (f i), ?_, ?_⟩
      · intro i
        exact ⟨realPoint (f i), ⟨f i, hf i, rfl⟩, rfl⟩
      · ext j
        simp [realPoint]
    · rintro ⟨a, ha, rfl⟩
      have hpoints : ∀ i, ∃ q ∈ L i, (t i : ℝ) • realPoint q = a i := by
        intro i
        obtain ⟨y, ⟨q, hq, rfl⟩, hqy⟩ := ha i
        exact ⟨q, hq, hqy⟩
      choose q hq hqa using hpoints
      refine ⟨∑ i, t i • q i, Iff.mpr (mem_weightedVertices L t _) ⟨q, hq, rfl⟩, ?_⟩
      rw [show (∑ i, a i) = ∑ i, (t i : ℝ) • realPoint (q i) by simp only [hqa]]
      ext j
      simp [realPoint]

theorem hull_weightedVertices {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (t : Fin n → ℚ) :
    hull (weightedVertices L t) = ∑ i, (t i : ℝ) • hull (L i) := by
  first
  | rw [hull, vertices_weightedVertices, convexHull_sum]
    simp only [convexHull_smul, hull]

theorem weightedSum_body {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (hL : ∀ i, 0 ∈ L i) (t : Fin n → ℚ) :
    (weightedSum (fun i => body (L i) (hL i)) (fun i => (t i : ℝ)) : Set (Space d)) =
      hull (weightedVertices L t) := by
  first
  | rw [weightedSum, coe_sum_body, hull_weightedVertices]
    rfl

/-- Pure rational approximate coefficient vector recovered from all prescribed
positive rational samples. -/
def approximateCoefficients {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (ε : ℚ) (hε : 0 < ε) : MultiIndex n d → ℚ :=
  fun α => ∑ j : Fin (interpolationSize n d), coefficientExtractionWeight α j *
    approximateHullVolume (weightedVertices L (interpolationWeight j)) ε hε

theorem approximateCoefficients_correct {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (hL : ∀ i, 0 ∈ L i) {c : Coefficients n d}
    (hc : Realizes (fun i => body (L i) (hL i)) c) (ε : ℚ) (hε : 0 < ε)
    (α : MultiIndex n d) :
    |(approximateCoefficients L ε hε α : ℝ) - c α| ≤
      (coefficientExtractionBound n d : ℝ) * (ε : ℝ) := by
  first
  | rw [coefficient_eq_rational_samples c α]
    simp only [approximateCoefficients, Rat.cast_sum, Rat.cast_mul, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j : Fin (interpolationSize n d),
          |(coefficientExtractionWeight α j : ℝ)| * (ε : ℝ) := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_sub, abs_mul, hc _ (fun i => by exact_mod_cast (interpolationWeight_pos j i).le)]
        change |(coefficientExtractionWeight α j : ℝ)| *
          |(approximateHullVolume _ ε hε : ℝ) - volume.real
            (weightedSum (fun i => body (L i) (hL i))
              (fun i => (interpolationWeight j i : ℝ)) : Set (Space d))| ≤ _
        rw [weightedSum_body]
        exact mul_le_mul_of_nonneg_left (approximateHullVolume_correct _ ε hε).le (abs_nonneg _)
      _ = (∑ j : Fin (interpolationSize n d), |(coefficientExtractionWeight α j : ℝ)|) * (ε : ℝ) :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ (coefficientExtractionBound n d : ℝ) * (ε : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by exact_mod_cast hε.le)
        simp only [coefficientExtractionBound, Rat.cast_sum, Rat.cast_abs]
        exact Finset.single_le_sum
          (fun β _ => Finset.sum_nonneg (fun j _ => abs_nonneg (coefficientExtractionWeight β j : ℝ)))
          (Finset.mem_univ α)

end DiagonalVolumePolynomials.RationalHulls
end -- closes the original EOF section from source line 10
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/rational_hull_sampling.lean -/

/- BEGIN SOURCE: volume_polynomials/rational_grid_bodies.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Finite rational grids for every bounded convex body

The enumerable objects are ordered sublists of a finite rational grid,
containing the origin. Every compact convex body in the prescribed box and
containing the origin has a listed convex hull at Hausdorff distance at most
`1/(k+1)`. The approximation theorem covers all dimensions and degenerate bodies.
-/

open Set Metric
open scoped BigOperators Pointwise

namespace DiagonalVolumePolynomials.RationalHulls

def coordinateGrid (R k : ℕ) : List ℚ :=
  List.ofFn (fun i : Fin (2 * R * (k + 1) + 1) =>
    ((i.val : ℚ) - (R : ℚ) * (k + 1)) / (k + 1))

theorem zero_mem_coordinateGrid (R k : ℕ) : (0 : ℚ) ∈ coordinateGrid R k := by
  first
  | apply List.mem_ofFn.mpr
    refine ⟨⟨R * (k + 1),
      Nat.lt_succ_of_le (Nat.mul_le_mul_right (k + 1) (by omega))⟩, ?_⟩
    simp

theorem abs_le_of_mem_coordinateGrid {R k : ℕ} {q : ℚ}
    (hq : q ∈ coordinateGrid R k) : |q| ≤ (R : ℚ) := by
  first
  | obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    have hk : 0 < (k : ℚ) + 1 := by positivity
    have hi : (i.val : ℚ) ≤ 2 * (R : ℚ) * ((k : ℚ) + 1) := by
      exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    have hi0 : 0 ≤ (i.val : ℚ) := by positivity
    rw [abs_le]
    constructor
    · apply (le_div_iff₀ hk).mpr
      nlinarith
    · apply (div_le_iff₀ hk).mpr
      nlinarith

theorem exists_coordinateGrid_near {R k : ℕ} {x : ℝ}
    (hx : -(R : ℝ) ≤ x ∧ x ≤ (R : ℝ)) :
    ∃ q ∈ coordinateGrid R k, |x - (q : ℝ)| ≤ 1 / ((k : ℝ) + 1) := by
  first
  | let a : ℝ := ((k : ℝ) + 1) * (x + (R : ℝ))
    have ha : 0 ≤ a := mul_nonneg (by positivity) (by linarith)
    have hb : a ≤ (2 * R * (k + 1) : ℕ) := by
      dsimp [a]
      push_cast
      nlinarith
    let i : Fin (2 * R * (k + 1) + 1) :=
      ⟨⌊a⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hb)⟩
    let q : ℚ := ((i.val : ℚ) - (R : ℚ) * (k + 1)) / (k + 1)
    refine ⟨q, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
    have hk : 0 < (k : ℝ) + 1 := by positivity
    have hlo := Nat.floor_le ha
    have hhi := Nat.lt_floor_add_one a
    have hq : (q : ℝ) * ((k : ℝ) + 1) = (⌊a⌋₊ : ℝ) - (R : ℝ) * ((k : ℝ) + 1) := by
      dsimp [q, i]
      push_cast
      exact div_mul_cancel₀ _ hk.ne'
    have hnonneg : 0 ≤ x - (q : ℝ) := by
      apply (mul_nonneg_iff_of_pos_right hk).mp
      dsimp [a] at hlo
      nlinarith
    rw [abs_of_nonneg hnonneg]
    apply (le_div_iff₀ hk).mpr
    dsimp [a] at hhi
    nlinarith

def vertexGrid (d R k : ℕ) : List (RationalPoint d) :=
  selections (fun _ : Fin d => coordinateGrid R k)

theorem mem_vertexGrid {d R k : ℕ} (v : RationalPoint d) :
    v ∈ vertexGrid d R k ↔ ∀ i, v i ∈ coordinateGrid R k := mem_selections _ _

theorem zero_mem_vertexGrid (d R k : ℕ) : (0 : RationalPoint d) ∈ vertexGrid d R k :=
  Iff.mpr (mem_vertexGrid 0) (fun _ => zero_mem_coordinateGrid R k)

theorem vertexGrid_bounded {d R k : ℕ} {v : RationalPoint d}
    (hv : v ∈ vertexGrid d R k) (i : Fin d) : |v i| ≤ (R : ℚ) :=
  abs_le_of_mem_coordinateGrid (Iff.mp (mem_vertexGrid v) hv i)

theorem exists_vertexGrid_near {d R k : ℕ} {x : Space d}
    (hx : x ∈ Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ))) :
    ∃ v ∈ vertexGrid d R k, dist x (realPoint v) ≤ 1 / ((k : ℝ) + 1) := by
  first
  | choose v hv hdist using fun i => exists_coordinateGrid_near (R := R) (k := k)
      (x := x i) ⟨hx.1 i, hx.2 i⟩
    refine ⟨v, Iff.mpr (mem_vertexGrid v) hv, ?_⟩
    exact (dist_pi_le_iff (by positivity)).mpr
      (fun i => by simpa only [Real.dist_eq, realPoint] using hdist i)

/-- All finite vertex-list candidates. Membership is an executable rational
list predicate, and every candidate is a nonempty actual body. -/
def candidates (d R k : ℕ) : List (List (RationalPoint d)) :=
  (vertexGrid d R k).sublists.filter (fun L => 0 ∈ L)

theorem mem_candidates {d R k : ℕ} (L : List (RationalPoint d)) :
    L ∈ candidates d R k ↔ L.Sublist (vertexGrid d R k) ∧ 0 ∈ L := by
  first
  | simp [candidates, List.mem_sublists]

theorem candidate_bounded {d R k : ℕ} (L : List (RationalPoint d))
    (hL : L ∈ candidates d R k) :
    (body L (Iff.mp (mem_candidates L) hL).2 : Set (Space d)) ⊆
      Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ)) := by
  first
  | apply body_subset_box L _ (R : ℚ)
    intro v hv i
    exact vertexGrid_bounded ((Iff.mp (mem_candidates L) hL).1.subset hv) i

/-- Quantitative completeness of the finite rational body enumeration. -/
theorem exists_candidate_near {d R k : ℕ} (K : Body d)
    (h0 : (0 : Space d) ∈ K)
    (hbox : (K : Set (Space d)) ⊆ Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ))) :
    ∃ L, ∃ hL : L ∈ candidates d R k,
      dist K (body L (Iff.mp (mem_candidates L) hL).2) ≤ 1 / ((k : ℝ) + 1) := by
  first
  | classical
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 ≤ ε := by positivity
    let P : RationalPoint d → Prop := fun v => ∃ x ∈ K, dist (realPoint v) x ≤ ε
    let L : List (RationalPoint d) := (vertexGrid d R k).filter (fun v => P v)
    have hL0 : (0 : RationalPoint d) ∈ L := by
      apply List.mem_filter.mpr
      refine ⟨zero_mem_vertexGrid d R k, ?_⟩
      simp only [decide_eq_true_eq]
      exact ⟨0, h0, by simpa only [realPoint_zero, dist_self] using hε⟩
    have hL : L ∈ candidates d R k :=
      Iff.mpr (mem_candidates L) ⟨List.filter_sublist, hL0⟩
    let Q := body L hL0
    have hQ : (Q : Set (Space d)) ⊆ (K : Set (Space d)) + closedBall 0 ε := by
      apply convexHull_min _ (K.convex.add (convex_closedBall _ _))
      rintro y ⟨v, hv, rfl⟩
      have hv' : v ∈ vertexGrid d R k ∧ P v := by
        simpa only [L, List.mem_filter, decide_eq_true_eq, Set.mem_setOf_eq] using hv
      obtain ⟨x, hx, hdist⟩ := hv'.2
      refine ⟨x, hx, realPoint v - x, ?_, by abel⟩
      simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hdist
    refine ⟨L, hL, ?_⟩
    change hausdorffDist (K : Set (Space d)) (Q : Set (Space d)) ≤ ε
    apply hausdorffDist_le_of_mem_dist hε
    · intro x hx
      obtain ⟨v, hv, hdist⟩ := exists_vertexGrid_near (hbox hx)
      have hvm : v ∈ L := by
        apply List.mem_filter.mpr
        refine ⟨hv, ?_⟩
        simp only [decide_eq_true_eq]
        exact ⟨x, hx, by rwa [dist_comm]⟩
      exact ⟨realPoint v, subset_convexHull ℝ _ ⟨v, hvm, rfl⟩, hdist⟩
    · intro y hy
      obtain ⟨x, hx, z, hz, rfl⟩ := hQ hy
      refine ⟨x, hx, ?_⟩
      simpa only [mem_closedBall, dist_eq_norm, sub_zero, add_sub_cancel_left] using hz

/-- All candidate tuples, generated by the same finite-list product algorithm. -/
def candidateTuples (n d R k : ℕ) : List (Fin n → List (RationalPoint d)) :=
  selections (fun _ : Fin n => candidates d R k)

theorem mem_candidateTuples {n d R k : ℕ} (L : Fin n → List (RationalPoint d)) :
    L ∈ candidateTuples n d R k ↔ ∀ i, L i ∈ candidates d R k := mem_selections _ _

end DiagonalVolumePolynomials.RationalHulls
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/rational_grid_bodies.lean -/

/- BEGIN SOURCE: volume_polynomials/volume_lipschitz.lean -/
section

@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# An explicit volume modulus on a bounded box

Coefficient nonnegativity bounds the volume added by a small Minkowski summand.
Hausdorff distance in `Space d` is the supremum norm, so its unit ball is a cube.
Combining these facts gives a rational uniform modulus for the effective nets.
This follows polynomiality; the qualitative continuity used to prove
polynomiality was established independently by dominated convergence.
-/

open Set MeasureTheory Finset Metric
open scoped Pointwise BigOperators

namespace DiagonalVolumePolynomials

def coordinateCube (d : ℕ) : Body d where
  carrier := Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ))
  convex' := convex_Icc _ _
  isCompact' := isCompact_Icc
  nonempty' := ⟨0, ⟨fun _ => neg_nonpos.mpr zero_le_one, fun _ => zero_le_one⟩⟩

/-- Every nonconstant power of a number in `[0,1]` is bounded by that number. -/
theorem bodyVolume_add_smul_sub_le {d : ℕ} (K L : Body d) {h : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    bodyVolume (K + h • L) - bodyVolume K ≤ h * bodyVolume (K + L) := by
  first
  | obtain ⟨c, hc, hr⟩ := exists_nonnegative_volume_polynomial ![K, L]
    have heval (s : ℝ) (hs : 0 ≤ s) :
        (∑ α : MultiIndex 2 d, c α * s ^ (α.1 1 : ℕ)) = bodyVolume (K + s • L) := by
      first
      | have hnonneg : ∀ i : Fin 2, 0 ≤ (![1, s] : Fin 2 → ℝ) i := by
          intro i
          fin_cases i <;> simp [hs]
        simpa [evaluate, volumeFunction, weightedSum, Fin.sum_univ_two,
          Fin.prod_univ_two] using hr ![1, s] hnonneg
    have heval0 : (∑ α : MultiIndex 2 d, c α * (0 : ℝ) ^ (α.1 1 : ℕ)) = bodyVolume K := by
      first
      | simpa only [body_zero_smul, add_zero] using heval 0 le_rfl
    have heval1 : (∑ α : MultiIndex 2 d, c α) = bodyVolume (K + L) := by
      first
      | simpa only [one_pow, mul_one, one_smul] using heval 1 zero_le_one
    rw [← heval h hh0, ← heval0, ← heval1, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro α _
    by_cases hk : (α.1 1 : ℕ) = 0
    · simpa only [hk, pow_zero, mul_one, sub_self] using mul_nonneg hh0 (hc α)
    · simp only [zero_pow hk, mul_zero, sub_zero]
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left (pow_le_of_le_one hh0 hh1 hk) (hc α)

/-- Hausdorff control gives literal Minkowski containment in the coordinate cube. -/
theorem body_le_add_coordinateCube_of_dist_le {d : ℕ} (K L : Body d)
    {h : ℝ} (hh : 0 ≤ h) (hKL : dist K L ≤ h) : K ≤ L + h • coordinateCube d := by
  first
  | rcases hh.eq_or_lt with heq | hpos
    · have hz : h = 0 := heq.symm
      rw [hz] at hKL ⊢
      have hsame : K = L := dist_le_zero.mp hKL
      rw [hsame, body_zero_smul, add_zero]
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
      have hnorm : ‖x - y‖ ≤ h := by
        first
        | rw [← dist_eq_norm, ← hxy]
          exact (infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEDist_ne_top).trans hKL
      let u : Space d := h⁻¹ • (x - y)
      have hu : u ∈ coordinateCube d := by
        first
        | have habs : ∀ i, |u i| ≤ 1 := by
            intro i
            have hi : |(x - y) i| ≤ h := by
              calc
                |(x - y) i| = ‖(x - y) i‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
                _ ≤ h := hnorm
            change |h⁻¹ * (x - y) i| ≤ 1
            rw [abs_mul, abs_inv, abs_of_pos hpos]
            calc
              h⁻¹ * |(x - y) i| ≤ h⁻¹ * h :=
                mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hpos.le)
              _ = 1 := inv_mul_cancel₀ hpos.ne'
          exact ⟨fun i => (abs_le.mp (habs i)).1, fun i => (abs_le.mp (habs i)).2⟩
      have hscaled : h • u = x - y := by
        first
        | simp only [u, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      exact Set.mem_add.mpr ⟨y, hy, x - y, ⟨u, hu, hscaled⟩, by abel⟩

theorem bodyVolume_add_coordinateCube_le {d : ℕ} (K : Body d) {R : ℝ}
    (hR : 0 ≤ R) (hK : (K : Set (Space d)) ⊆ Icc (fun _ => -R) (fun _ => R)) :
    bodyVolume (K + coordinateCube d) ≤ (2 * R + 2) ^ d := by
  first
  | have hsub : ((K + coordinateCube d : Body d) : Set (Space d)) ⊆
        Icc (fun _ => -(R + 1)) (fun _ => R + 1) := by
      first
      | rintro _ ⟨x, hx, y, hy, rfl⟩
        have hx' := hK hx
        change y ∈ Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ => (1 : ℝ)) at hy
        constructor
        · intro i
          change -(R + 1) ≤ x i + y i
          linarith [hx'.1 i, hy.1 i]
        · intro i
          change x i + y i ≤ R + 1
          linarith [hx'.2 i, hy.2 i]
    have hbound := measureReal_mono hsub
      (show volume (Icc (fun _ : Fin d => -(R + 1)) (fun _ => R + 1)) ≠ ⊤ from
        isCompact_Icc.measure_lt_top.ne)
    have hbox : volume.real (Icc (fun _ : Fin d => -(R + 1)) (fun _ => R + 1)) =
        (2 * R + 2) ^ d := by
      first
      | rw [measureReal_def, Real.volume_Icc_pi_toReal
          (show (fun _ : Fin d => -(R + 1)) ≤ (fun _ => R + 1) from
            fun _ => by linarith)]
        simp only [show R + 1 - -(R + 1) = 2 * R + 2 by ring,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact hbound.trans_eq hbox

/-- Explicit uniform continuity of volume on all convex bodies in the box,
including arbitrarily thin and lower-dimensional ones. -/
theorem abs_bodyVolume_sub_le_of_dist_le {d : ℕ} (K L : Body d) {R h : ℝ}
    (hR : 0 ≤ R) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hK : (K : Set (Space d)) ⊆ Icc (fun _ => -R) (fun _ => R))
    (hL : (L : Set (Space d)) ⊆ Icc (fun _ => -R) (fun _ => R))
    (hKL : dist K L ≤ h) :
    |bodyVolume K - bodyVolume L| ≤ h * (2 * R + 2) ^ d := by
  first
  | have hforward : bodyVolume K - bodyVolume L ≤ h * (2 * R + 2) ^ d := by
      first
      | calc
          _ ≤ bodyVolume (L + h • coordinateCube d) - bodyVolume L :=
            sub_le_sub_right (bodyVolume_mono (body_le_add_coordinateCube_of_dist_le K L hh0 hKL)) _
          _ ≤ h * bodyVolume (L + coordinateCube d) := bodyVolume_add_smul_sub_le L _ hh0 hh1
          _ ≤ h * (2 * R + 2) ^ d :=
            mul_le_mul_of_nonneg_left (bodyVolume_add_coordinateCube_le L hR hL) hh0
    have hreverse : bodyVolume L - bodyVolume K ≤ h * (2 * R + 2) ^ d := by
      first
      | calc
          _ ≤ bodyVolume (K + h • coordinateCube d) - bodyVolume K :=
            sub_le_sub_right (bodyVolume_mono (body_le_add_coordinateCube_of_dist_le L K hh0
              (by rwa [dist_comm]))) _
          _ ≤ h * bodyVolume (K + coordinateCube d) := bodyVolume_add_smul_sub_le K _ hh0 hh1
          _ ≤ h * (2 * R + 2) ^ d :=
            mul_le_mul_of_nonneg_left (bodyVolume_add_coordinateCube_le K hR hK) hh0
    exact abs_le.mpr ⟨by linarith, hforward⟩

end DiagonalVolumePolynomials
end -- closes the original EOF section from source line 12
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/volume_lipschitz.lean -/

/- BEGIN SOURCE: volume_polynomials/coefficient_modulus.lean -/
section

@[expose] public section

set_option autoImplicit false

/-!
# A rational modulus for all ordinary coefficients

The coefficient map is controlled by the literal Hausdorff distances of the
input bodies. The constants are explicit rational expressions in the dimension,
number of bodies, box radius, and rational interpolation data. No effective
modulus is inferred merely from qualitative compactness or continuity.
-/

open Set Finset MeasureTheory Metric
open scoped Pointwise BigOperators

namespace DiagonalVolumePolynomials

section Geometry

theorem exists_near_weightedSum {n d : ℕ} (K L : Fin n → Body d)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) {ε : ℝ}
    (hKL : ∀ i, dist (K i) (L i) ≤ ε) {x : Space d}
    (hx : x ∈ weightedSum K t) :
    ∃ y ∈ weightedSum L t, dist x y ≤ ε * ∑ i, t i := by
  first
  | classical
    obtain ⟨a, ha, hax⟩ := (mem_sum_body (fun i => t i • K i) x).mp hx
    have hpoints : ∀ i, ∃ p ∈ K i, t i • p = a i := by
      first
      | intro i
        exact Set.mem_smul_set.mp (ha i)
    choose p hp hpa using hpoints
    choose q hq hdist using fun i =>
      (L i).isCompact.exists_infDist_eq_dist (L i).nonempty (p i)
    have hpq : ∀ i, dist (p i) (q i) ≤ ε := by
      first
      | intro i
        rw [← hdist i]
        exact (infDist_le_hausdorffDist_of_mem (hp i)
          ConvexBody.hausdorffEDist_ne_top).trans (hKL i)
    have hpx : ∑ i, t i • p i = x := by
      first
      | simpa only [hpa] using hax
    refine ⟨∑ i, t i • q i, (mem_sum_body _ _).mpr
      ⟨fun i => t i • q i, fun i => ⟨q i, hq i, rfl⟩, rfl⟩, ?_⟩
    rw [← hpx, dist_eq_norm, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, ‖t i • p i - t i • q i‖ := norm_sum_le _ _
      _ = ∑ i, t i * dist (p i) (q i) := by
        first
        | apply Finset.sum_congr rfl
          intro i _
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (ht i), dist_eq_norm]
      _ ≤ ∑ i, t i * ε := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hpq i) (ht i)
      _ = ε * ∑ i, t i := by rw [← Finset.sum_mul, mul_comm]

theorem dist_weightedSum_le {n d : ℕ} (K L : Fin n → Body d)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) {ε : ℝ} (hε : 0 ≤ ε)
    (hKL : ∀ i, dist (K i) (L i) ≤ ε) :
    dist (weightedSum K t) (weightedSum L t) ≤ ε * ∑ i, t i := by
  first
  | change hausdorffDist (weightedSum K t : Set (Space d))
      (weightedSum L t : Set (Space d)) ≤ _
    exact hausdorffDist_le_of_mem_dist (mul_nonneg hε (Finset.sum_nonneg fun i _ => ht i))
      (fun _ hx => exists_near_weightedSum K L t ht hKL hx)
      (fun _ hy => exists_near_weightedSum L K t ht
        (fun i => by simpa only [dist_comm] using hKL i) hy)

theorem weightedSum_subset_box {n d : ℕ} (K : Fin n → Body d)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) {R : ℝ}
    (hK : ∀ i, (K i : Set (Space d)) ⊆ Icc (fun _ => -R) (fun _ => R)) :
    (weightedSum K t : Set (Space d)) ⊆
      Icc (fun _ => -(R * ∑ i, t i)) (fun _ => R * ∑ i, t i) := by
  first
  | intro x hx
    obtain ⟨a, ha, rfl⟩ := (mem_sum_body (fun i => t i • K i) x).mp hx
    have hpoints : ∀ i, ∃ p ∈ K i, t i • p = a i := by
      first
      | intro i
        exact Set.mem_smul_set.mp (ha i)
    choose p hp hpa using hpoints
    have hupper (j : Fin d) : (∑ i, a i) j ≤ R * ∑ i, t i := by
      first
      | simp only [Finset.sum_apply, ← hpa, Pi.smul_apply, smul_eq_mul]
        calc
          _ ≤ ∑ i, t i * R := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left ((hK i (hp i)).2 j) (ht i)
          _ = R * ∑ i, t i := by rw [← Finset.sum_mul, mul_comm]
    have hlower (j : Fin d) : -(R * ∑ i, t i) ≤ (∑ i, a i) j := by
      first
      | simp only [Finset.sum_apply, ← hpa, Pi.smul_apply, smul_eq_mul]
        calc
          _ = ∑ i, t i * -R := by rw [← Finset.sum_mul]; ring
          _ ≤ _ := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left ((hK i (hp i)).1 j) (ht i)
    exact ⟨hlower, hupper⟩

end Geometry

/-- One strict rational bound for the sum of every interpolation weight vector. -/
def interpolationWeightBound (n d : ℕ) : ℚ :=
  1 + ∑ j : Fin (interpolationSize n d), ∑ i : Fin n, interpolationWeight j i

theorem interpolationWeightBound_pos (n d : ℕ) : 0 < interpolationWeightBound n d := by
  first
  | exact add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
        (interpolationWeight_pos j i).le)

theorem interpolationWeight_sum_le {n d : ℕ} (j : Fin (interpolationSize n d)) :
    (∑ i : Fin n, interpolationWeight j i) ≤ interpolationWeightBound n d := by
  first
  | apply (Finset.single_le_sum
      (fun k _ => Finset.sum_nonneg fun i _ => (interpolationWeight_pos k i).le)
      (Finset.mem_univ j)).trans
    exact le_add_of_nonneg_left zero_le_one

/-- Entirely rational coefficient-modulus constant for bodies in `[-R,R]^d`. -/
def coefficientModulus (n d : ℕ) (R : ℚ) : ℚ :=
  coefficientExtractionBound n d * interpolationWeightBound n d *
    (2 * R * interpolationWeightBound n d + 2) ^ d

/-- Uniform coefficient control, including lower-dimensional bodies. The only
smallness restriction is on the approximation error, not on the geometry. -/
theorem Realizes.coefficient_sub_le_of_dist_le {n d : ℕ}
    {K L : Fin n → Body d} {c c' : Coefficients n d}
    (hc : Realizes K c) (hc' : Realizes L c') (R : ℚ) (hR : 0 ≤ R)
    (hK : ∀ i, (K i : Set (Space d)) ⊆ Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ)))
    (hL : ∀ i, (L i : Set (Space d)) ⊆ Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ)))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ε * (interpolationWeightBound n d : ℝ) ≤ 1)
    (hKL : ∀ i, dist (K i) (L i) ≤ ε) (α : MultiIndex n d) :
    |c α - c' α| ≤ ε * (coefficientModulus n d R : ℝ) := by
  first
  | let T : ℝ := interpolationWeightBound n d
    have hT : 0 < T := by
      first
      | dsimp [T]
        exact_mod_cast interpolationWeightBound_pos n d
    have hR' : 0 ≤ (R : ℝ) := by exact_mod_cast hR
    have hη : 0 ≤ ε * T * (2 * (R : ℝ) * T + 2) ^ d := by positivity
    have hsamples : ∀ j : Fin (interpolationSize n d),
        |evaluate c (fun i => (interpolationWeight j i : ℝ)) -
          evaluate c' (fun i => (interpolationWeight j i : ℝ))| ≤
            ε * T * (2 * (R : ℝ) * T + 2) ^ d := by
      first
      | intro j
        let t : Fin n → ℝ := fun i => interpolationWeight j i
        have ht : ∀ i, 0 ≤ t i := by
          intro i
          dsimp [t]
          exact_mod_cast (interpolationWeight_pos j i).le
        have hsum : ∑ i, t i ≤ T := by
          dsimp [t, T]
          exact_mod_cast interpolationWeight_sum_le j
        have hbox : ∀ P : Fin n → Body d,
            (∀ i, (P i : Set (Space d)) ⊆ Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ))) →
            (weightedSum P t : Set (Space d)) ⊆
              Icc (fun _ => -((R : ℝ) * T)) (fun _ => (R : ℝ) * T) := by
          intro P hP x hx
          obtain ⟨hlo, hhi⟩ := weightedSum_subset_box P t ht hP hx
          have hbound := mul_le_mul_of_nonneg_left hsum hR'
          exact ⟨fun k => (neg_le_neg hbound).trans (hlo k),
            fun k => (hhi k).trans hbound⟩
        rw [hc _ ht, hc' _ ht]
        simpa only [volumeFunction, mul_assoc] using
          abs_bodyVolume_sub_le_of_dist_le (weightedSum K t) (weightedSum L t)
          (mul_nonneg hR' hT.le) (mul_nonneg hε hT.le) hsmall
          (hbox K hK) (hbox L hL)
          ((dist_weightedSum_le K L t ht hε hKL).trans
            (mul_le_mul_of_nonneg_left hsum hε))
    have h := abs_coefficient_sub_le_of_samples c c' hη hsamples α
    convert h using 1
    simp only [coefficientModulus, Rat.cast_mul, Rat.cast_pow, Rat.cast_add,
      Rat.cast_ofNat]
    dsimp [T]
    ring

end DiagonalVolumePolynomials
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/coefficient_modulus.lean -/

/- BEGIN SOURCE: volume_polynomials/quadratic_separation.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Rational quadratic separation from certified finite rational nets

This file verifies the abstract separation step used in Section 8 of
`Volume polynomials and the Heine–Shephard problem`.

It does **not** assume or assert that a particular set is a volume-polynomial
locus. Its interface records every geometric input needed to apply the result:
a closed target, finite rational approximations to that target, and certified
vanishing errors in both directions. The centers need not lie exactly in the
target. Proving these inputs for convex bodies is a separate obligation.
-/

open scoped BigOperators Topology
open Filter Metric

namespace DiagonalVolumePolynomials.QuadraticSeparation

variable {ι : Type*} [Fintype ι]

abbrev Space (ι : Type*) := PiLp 2 (fun _ : ι => ℝ)

/-- A vector with rational coordinates, regarded as a Euclidean vector. -/
def ofRat (a : ι → ℚ) : Space ι := WithLp.toLp 2 (fun i => (a i : ℝ))

theorem real_norm_sq_eq (x : Space ι) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  first
  | simpa only [Real.norm_eq_abs, sq_abs] using (PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℝ) x)

@[simp] theorem ofRat_apply (a : ι → ℚ) (i : ι) : ofRat a i = (a i : ℝ) := rfl

theorem denseRange_ofRat : DenseRange (ofRat (ι := ι)) := by
  first
  | have h : DenseRange (fun a : ι → ℚ => fun i => (a i : ℝ)) :=
      DenseRange.piMap (fun _ => Rat.denseRange_cast)
    exact (PiLp.homeomorph 2 (fun _ : ι => ℝ)).symm.surjective.denseRange.comp h
      (PiLp.continuous_toLp 2 (fun _ : ι => ℝ))

/-- Squared distances between rational vectors can be tested using only rationals. -/
theorem dist_ofRat_sq (a b : ι → ℚ) :
    dist (ofRat a) (ofRat b) ^ 2 = ((∑ i, (a i - b i) ^ 2 : ℚ) : ℝ) := by
  first
  | rw [dist_eq_norm, real_norm_sq_eq]
    simp [ofRat, Rat.cast_sum]

/-- The precise interface supplied by the finite-net construction in Section 8.1. -/
structure Model (ι : Type*) [Fintype ι] where
  target : Set (Space ι)
  closed : IsClosed target
  net : ℕ → Finset (ι → ℚ)
  error : ℕ → ℚ
  error_nonneg : ∀ m, 0 ≤ error m
  error_tendsto : Tendsto (fun m => (error m : ℝ)) atTop (𝓝 0)
  net_near : ∀ m q, q ∈ net m →
    ∃ y ∈ target, dist (ofRat q) y ≤ (error m : ℝ)
  covers : ∀ m x, x ∈ target → ∃ q ∈ net m, dist x (ofRat q) ≤ (error m : ℝ)

namespace Model

variable (M : Model ι)

/-- The finite rational admission test (8.4), with the net's certified radius. -/
def Admitted (a : ι → ℚ) (r : ℚ) (m : ℕ) : Prop :=
  0 < r ∧ ∀ q ∈ M.net m, (r + M.error m) ^ 2 < ∑ i, (a i - q i) ^ 2

instance admittedDecidable (a : ι → ℚ) (r : ℚ) (m : ℕ) :
    Decidable (M.Admitted a r m) := by
  first
  | unfold Admitted
    infer_instance

/-- An admitted rational ball is disjoint from the target, with strict separation. -/
theorem admitted_separates {a : ι → ℚ} {r : ℚ} {m : ℕ}
    (ha : M.Admitted a r m) {x : Space ι} (hx : x ∈ M.target) :
    (r : ℝ) < dist x (ofRat a) := by
  first
  | obtain ⟨q, hq, hdist⟩ := M.covers m x hx
    have hr : 0 < (r : ℝ) := by exact_mod_cast ha.1
    have he : 0 ≤ (M.error m : ℝ) := by exact_mod_cast M.error_nonneg m
    have hsq : ((r : ℝ) + (M.error m : ℝ)) ^ 2 < dist (ofRat a) (ofRat q) ^ 2 := by
      first
      | rw [dist_ofRat_sq]
        exact_mod_cast ha.2 q hq
    have hlt : (r : ℝ) + (M.error m : ℝ) < dist (ofRat a) (ofRat q) :=
      (sq_lt_sq₀ (by positivity) dist_nonneg).mp hsq
    have htri := dist_triangle (ofRat a) x (ofRat q)
    rw [dist_comm (ofRat a) x] at htri
    linarith

/-- Every point outside the closed target belongs to an admitted rational ball. -/
theorem exists_admitted_of_not_mem {x : Space ι} (hx : x ∉ M.target) :
    ∃ a : ι → ℚ, ∃ r : ℚ, ∃ m : ℕ,
      M.Admitted a r m ∧ dist x (ofRat a) < (r : ℝ) := by
  first
  | obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp M.closed.isOpen_compl x hx
    obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp denseRange_ofRat x (δ / 8) (by positivity)
    obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show δ / 4 < δ / 2 by linarith)
    have hevent : ∀ᶠ m in atTop, (M.error m : ℝ) < δ / 8 :=
      M.error_tendsto.eventually (gt_mem_nhds (by positivity))
    obtain ⟨m, hm⟩ := hevent.exists
    have hr : 0 < (r : ℝ) := by linarith
    refine ⟨a, r, m, ⟨?_, ?_⟩, ?_⟩
    · exact_mod_cast hr
    · intro q hq
      obtain ⟨y, hy, hqy⟩ := M.net_near m q hq
      have hδy : δ ≤ dist x y := by
        first
        | by_contra! h
          exact hball (by simpa [Metric.mem_ball, dist_comm] using h) hy
      have hxy := dist_triangle x (ofRat q) y
      have htri := dist_triangle x (ofRat a) (ofRat q)
      have hlt : (r : ℝ) + (M.error m : ℝ) < dist (ofRat a) (ofRat q) := by
        first
        | linarith
      have he : 0 ≤ (M.error m : ℝ) := by exact_mod_cast M.error_nonneg m
      have hsq := (sq_lt_sq₀ (by positivity : 0 ≤ (r : ℝ) + (M.error m : ℝ))
        dist_nonneg).mpr hlt
      rw [dist_ofRat_sq] at hsq
      exact_mod_cast hsq
    · linarith

/-- The exact rational-ball characterization before homogenizing (8.5). -/
theorem mem_iff_admitted_balls (x : Space ι) :
    x ∈ M.target ↔
      ∀ (a : ι → ℚ) (r : ℚ) (m : ℕ), M.Admitted a r m →
        (r : ℝ) ^ 2 ≤ dist x (ofRat a) ^ 2 := by
  first
  | constructor
    · intro hx a r m ha
      have hr : 0 ≤ (r : ℝ) := by exact_mod_cast ha.1.le
      exact (sq_le_sq₀ hr dist_nonneg).mpr (M.admitted_separates ha hx).le
    · intro h
      by_contra hx
      obtain ⟨a, r, m, hadm, hdist⟩ := M.exists_admitted_of_not_mem hx
      have hr : 0 ≤ (r : ℝ) := by exact_mod_cast hadm.1.le
      have hlt := (sq_lt_sq₀ dist_nonneg hr).mpr hdist
      exact (not_lt_of_ge (h a r m hadm)) hlt

/-- The finite tests at every scale characterize membership in the closed target. -/
theorem mem_iff_all_finite_tests (x : Space ι) :
    x ∈ M.target ↔ ∀ m, ∃ q ∈ M.net m, dist x (ofRat q) ≤ (M.error m : ℝ) := by
  first
  | refine ⟨fun hx m => M.covers m x hx, ?_⟩
    intro h
    by_contra hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp M.closed.isOpen_compl x hx
    obtain ⟨m, hm⟩ :=
      (M.error_tendsto.eventually (gt_mem_nhds (by positivity : 0 < δ / 2))).exists
    obtain ⟨q, hq, hdist⟩ := h m
    obtain ⟨y, hy, hqy⟩ := M.net_near m q hq
    have hxy : dist x y < δ := by
      first
      | have htri := dist_triangle x (ofRat q) y
        linarith
    exact hball (by simpa [Metric.mem_ball, dist_comm] using hxy) hy

end Model

/-- The paper's exact rational nets are a special case of the certified
approximate-net interface. This constructor makes the equivalence explicit. -/
def Model.ofExact (target : Set (Space ι)) (closed : IsClosed target)
    (net : ℕ → Finset (ι → ℚ)) (error : ℕ → ℚ)
    (error_nonneg : ∀ m, 0 ≤ error m)
    (error_tendsto : Tendsto (fun m => (error m : ℝ)) atTop (𝓝 0))
    (net_mem : ∀ m q, q ∈ net m → ofRat q ∈ target)
    (covers : ∀ m x, x ∈ target → ∃ q ∈ net m, dist x (ofRat q) ≤ (error m : ℝ)) :
    Model ι where
  target := target
  closed := closed
  net := net
  error := error
  error_nonneg := error_nonneg
  error_tendsto := error_tendsto
  net_near := by
    first
    | intro m q hq
      refine ⟨ofRat q, net_mem m q hq, ?_⟩
      have hm : 0 ≤ (error m : ℝ) := by exact_mod_cast error_nonneg m
      simpa only [dist_self] using hm
  covers := covers

/-- Sum of the ordinary coefficients. -/
def total (c : Space ι) : ℝ := ∑ i, c i

/-- Division by the coefficient sum, used only with a proved nonzero sum. -/
noncomputable def normalize (c : Space ι) : Space ι := (total c)⁻¹ • c

/-- The real quadratic form in (8.5), written intrinsically in Euclidean space. -/
noncomputable def quadratic (a : ι → ℚ) (r : ℚ) (c : Space ι) : ℝ :=
  ‖c - total c • ofRat a‖ ^ 2 - (r : ℝ) ^ 2 * total c ^ 2

theorem quadratic_eq_sum (a : ι → ℚ) (r : ℚ) (c : Space ι) :
    quadratic a r c = ∑ i, (c i - total c * (a i : ℝ)) ^ 2 -
      (r : ℝ) ^ 2 * total c ^ 2 := by
  first
  | rw [quadratic, real_norm_sq_eq]
    rfl

@[simp] theorem total_zero : total (0 : Space ι) = 0 := by simp [total]

@[simp] theorem total_smul (t : ℝ) (c : Space ι) : total (t • c) = t * total c := by
  first
  | simp [total, Finset.mul_sum]

@[simp] theorem quadratic_zero (a : ι → ℚ) (r : ℚ) :
    quadratic a r (0 : Space ι) = 0 := by simp [quadratic]

/-- Exact homogeneity: each admitted inequality is a homogeneous quadratic. -/
theorem quadratic_smul (a : ι → ℚ) (r : ℚ) (t : ℝ) (c : Space ι) :
    quadratic a r (t • c) = t ^ 2 * quadratic a r c := by
  first
  | simp only [quadratic, total_smul, mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
    rw [mul_pow, sq_abs]
    ring

theorem quadratic_eq_normalized (a : ι → ℚ) (r : ℚ) (c : Space ι)
    (hc : total c ≠ 0) :
    quadratic a r c = total c ^ 2 *
      (dist (normalize c) (ofRat a) ^ 2 - (r : ℝ) ^ 2) := by
  first
  | have heq : c - total c • ofRat a = total c • (normalize c - ofRat a) := by
      first
      | simp [normalize, smul_sub, smul_smul, hc]
    rw [quadratic, heq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, dist_eq_norm]
    ring

/-- Rational polynomial representing exactly the real quadratic form. -/
noncomputable def rationalForm (a : ι → ℚ) (r : ℚ) : MvPolynomial ι ℚ :=
  ∑ i, (MvPolynomial.X i - (∑ j, MvPolynomial.X j) * MvPolynomial.C (a i)) ^ 2 -
    MvPolynomial.C (r ^ 2) * (∑ j, MvPolynomial.X j) ^ 2

theorem eval_rationalForm (a : ι → ℚ) (r : ℚ) (c : Space ι) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun i => c i) (rationalForm a r) =
      quadratic a r c := by
  first
  | rw [quadratic_eq_sum]
    simp [rationalForm, total, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sub,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_mul]

/-- The polynomial form, not merely its evaluation, is homogeneous of degree two. -/
theorem rationalForm_isHomogeneous (a : ι → ℚ) (r : ℚ) :
    (rationalForm a r).IsHomogeneous 2 := by
  first
  | have hsum : (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι ℚ)).IsHomogeneous 1 :=
      MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => MvPolynomial.isHomogeneous_X _ i)
    unfold rationalForm
    apply MvPolynomial.IsHomogeneous.sub
    · apply MvPolynomial.IsHomogeneous.sum
      intro i _
      have hlin : (MvPolynomial.X i - (∑ j, MvPolynomial.X j) *
          MvPolynomial.C (a i) : MvPolynomial ι ℚ).IsHomogeneous 1 := by
        first
        | apply (MvPolynomial.isHomogeneous_X _ i).sub
          simpa [mul_comm] using hsum.C_mul (a i)
      simpa using hlin.pow 2
    · exact (hsum.pow 2).C_mul (r ^ 2)

/-- A computable index type for the rational centers, radii, and net scales. -/
abbrev CertificateIndex (ι : Type*) := (ι → ℚ) × ℚ × ℕ

/-- Computable enumeration of the admitted descriptors, relative to the rational net data. -/
def enumeratedCertificate [Encodable ι] (M : Model ι) (k : ℕ) : Option (CertificateIndex ι) :=
  match Encodable.decode (α := CertificateIndex ι) k with
  | none => none
  | some (a, r, m) => if M.Admitted a r m then some (a, r, m) else none

/-- Every admitted descriptor is returned at its explicit natural-number code. -/
theorem enumeratedCertificate_encode [Encodable ι] (M : Model ι)
    (a : ι → ℚ) (r : ℚ) (m : ℕ) (h : M.Admitted a r m) :
    enumeratedCertificate M (Encodable.encode (a, r, m)) = some (a, r, m) := by
  first
  | simp [enumeratedCertificate, h]

/-- An explicitly computable rational matrix of coefficients for (8.5). -/
def rationalMatrix [DecidableEq ι] (a : ι → ℚ) (r : ℚ) (i j : ι) : ℚ :=
  (if i = j then 1 else 0) - a i - a j + (∑ k, a k ^ 2) - r ^ 2

theorem quadratic_expansion (a : ι → ℚ) (r : ℚ) (c : Space ι) :
    quadratic a r c = (∑ i, c i ^ 2) -
      2 * total c * (∑ i, (a i : ℝ) * c i) +
      total c ^ 2 * ((∑ i, (a i : ℝ) ^ 2) - (r : ℝ) ^ 2) := by
  first
  | rw [quadratic_eq_sum]
    have h : (∑ i, (c i - total c * (a i : ℝ)) ^ 2) =
        (∑ i, c i ^ 2) - 2 * total c * (∑ i, (a i : ℝ) * c i) +
          total c ^ 2 * (∑ i, (a i : ℝ) ^ 2) := by
      first
      | calc
          _ = ∑ i, (c i ^ 2 - 2 * total c * ((a i : ℝ) * c i) +
              total c ^ 2 * (a i : ℝ) ^ 2) := by
            first
            | apply Finset.sum_congr rfl
              intro i _
              ring
          _ = _ := by
            first
            | simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h]
    ring

/-- The computable rational matrix evaluates to exactly (8.5), with every coefficient checked. -/
theorem quadratic_eq_matrix [DecidableEq ι] (a : ι → ℚ) (r : ℚ) (c : Space ι) :
    quadratic a r c = ∑ i, ∑ j, (rationalMatrix a r i j : ℝ) * c i * c j := by
  first
  | rw [quadratic_expansion]
    have hdiag : (∑ i, ∑ j, ((if i = j then 1 else 0 : ℝ) * c i * c j)) =
        ∑ i, c i ^ 2 := by
      first
      | simp [sq, ite_mul]
    have hleft : (∑ i, ∑ j, (a i : ℝ) * c i * c j) =
        (∑ i, (a i : ℝ) * c i) * total c := by
      first
      | calc
          _ = ∑ i, ((a i : ℝ) * c i) * total c := by
            first
            | apply Finset.sum_congr rfl
              intro i _
              rw [total, Finset.mul_sum]
          _ = _ := (Finset.sum_mul _ _ _).symm
    have hright : (∑ i, ∑ j, (a j : ℝ) * c i * c j) =
        total c * (∑ i, (a i : ℝ) * c i) := by
      first
      | calc
          _ = ∑ i, c i * (∑ j, (a j : ℝ) * c j) := by
            first
            | apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
          _ = _ := (Finset.sum_mul _ _ _).symm
    have hconst (t : ℝ) : (∑ i, ∑ j, t * c i * c j) = t * total c ^ 2 := by
      first
      | simp only [total, sq, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
    have hexpand : (∑ i, ∑ j, (rationalMatrix a r i j : ℝ) * c i * c j) =
        (∑ i, ∑ j, ((if i = j then 1 else 0 : ℝ) * c i * c j)) -
        (∑ i, ∑ j, (a i : ℝ) * c i * c j) -
        (∑ i, ∑ j, (a j : ℝ) * c i * c j) +
        (∑ i, ∑ j, ((∑ k, (a k : ℝ) ^ 2) - (r : ℝ) ^ 2) * c i * c j) := by
      first
      | simp only [rationalMatrix, Rat.cast_sub, Rat.cast_add, Rat.cast_sum, Rat.cast_pow,
          apply_ite, Rat.cast_one, Rat.cast_zero]
        simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        ring
    rw [hexpand, hdiag, hleft, hright, hconst]
    ring

/--
An explicit countable sequence of rational forms. Nonadmitted indices and unused
natural-number codes produce the zero form. Its rational descriptors are computed
by `enumeratedCertificate`; the `MvPolynomial` representation uses Mathlib's
noncomputable polynomial implementation.
-/
noncomputable def enumeratedForm [Encodable ι] (M : Model ι) (k : ℕ) : MvPolynomial ι ℚ :=
  match Encodable.decode (α := CertificateIndex ι) k with
  | none => 0
  | some (a, r, m) => if M.Admitted a r m then rationalForm a r else 0

theorem enumeratedForm_isHomogeneous [Encodable ι] (M : Model ι) (k : ℕ) :
    (enumeratedForm M k).IsHomogeneous 2 := by
  first
  | unfold enumeratedForm
    split
    · exact MvPolynomial.isHomogeneous_zero (σ := ι) (R := ℚ) 2
    · split
      · exact rationalForm_isHomogeneous _ _
      · exact MvPolynomial.isHomogeneous_zero (σ := ι) (R := ℚ) 2

/-- Enumerating all natural-number codes loses no admitted inequality. -/
theorem forall_enumerated_iff [Encodable ι] (M : Model ι) (c : Space ι) :
    (∀ k, 0 ≤ MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun i => c i) (enumeratedForm M k)) ↔
      ∀ (a : ι → ℚ) (r : ℚ) (m : ℕ), M.Admitted a r m → 0 ≤ quadratic a r c := by
  first
  | constructor
    · intro h a r m ha
      have hk := h (Encodable.encode (a, r, m))
      simpa [enumeratedForm, Encodable.encodek, ha, eval_rationalForm] using hk
    · intro h k
      unfold enumeratedForm
      split
      · simp
      · split
        · rw [eval_rationalForm]
          exact h _ _ _ ‹_›
        · simp

/-- A nonzero nonnegative coefficient vector has a strictly positive total. -/
theorem total_pos {c : Space ι} (hn : ∀ i, 0 ≤ c i) (hc : c ≠ 0) : 0 < total c := by
  first
  | have hnonneg : 0 ≤ total c := Finset.sum_nonneg (fun i _ => hn i)
    refine lt_of_le_of_ne hnonneg ?_
    intro heq
    apply hc
    ext i
    have hzero : ∀ i, c i = 0 := by
      first
      | simpa using (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp heq.symm
    exact hzero i

/--
The full abstract homogenized characterization.

The four hypotheses explicitly connect the target set to the intended coefficient
locus; none is silently treated as an axiom about convex geometry.
-/
theorem coefficient_characterization (M : Model ι) (V : Set (Space ι))
    (hzero : (0 : Space ι) ∈ V)
    (hnonneg : ∀ c ∈ V, ∀ i, 0 ≤ c i)
    (hnormalize : ∀ c ∈ V, c ≠ 0 → normalize c ∈ M.target)
    (hrealize : ∀ c, 0 < total c → normalize c ∈ M.target → c ∈ V)
    (c : Space ι) :
    c ∈ V ↔ (∀ i, 0 ≤ c i) ∧
      ∀ (a : ι → ℚ) (r : ℚ) (m : ℕ), M.Admitted a r m → 0 ≤ quadratic a r c := by
  first
  | constructor
    · intro hc
      refine ⟨hnonneg c hc, ?_⟩
      intro a r m ha
      by_cases hz : c = 0
      · simp [hz]
      have hs := total_pos (hnonneg c hc) hz
      rw [quadratic_eq_normalized _ _ _ hs.ne']
      apply mul_nonneg (sq_nonneg _)
      exact sub_nonneg.mpr ((M.mem_iff_admitted_balls _).mp (hnormalize c hc hz) a r m ha)
    · rintro ⟨hn, hq⟩
      by_cases hz : c = 0
      · simpa [hz] using hzero
      have hs := total_pos hn hz
      apply hrealize c hs
      apply (M.mem_iff_admitted_balls _).mpr
      intro a r m ha
      have hquad := hq a r m ha
      rw [quadratic_eq_normalized _ _ _ hs.ne'] at hquad
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (sq_pos_of_pos hs)).mp hquad)

/-- Countably indexed rational homogeneous quadratic forms give the same exact criterion. -/
theorem countable_coefficient_characterization [Encodable ι]
    (M : Model ι) (V : Set (Space ι))
    (hzero : (0 : Space ι) ∈ V)
    (hnonneg : ∀ c ∈ V, ∀ i, 0 ≤ c i)
    (hnormalize : ∀ c ∈ V, c ≠ 0 → normalize c ∈ M.target)
    (hrealize : ∀ c, 0 < total c → normalize c ∈ M.target → c ∈ V)
    (c : Space ι) :
    c ∈ V ↔ (∀ i, 0 ≤ c i) ∧
      ∀ k, 0 ≤ MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun i => c i) (enumeratedForm M k) := by
  first
  | rw [forall_enumerated_iff]
    exact coefficient_characterization M V hzero hnonneg hnormalize hrealize c

/-- Every vector outside the intended locus has one strictly violated finite certificate. -/
theorem exists_strict_certificate [Encodable ι]
    (M : Model ι) (V : Set (Space ι))
    (hzero : (0 : Space ι) ∈ V)
    (hnonneg : ∀ c ∈ V, ∀ i, 0 ≤ c i)
    (hnormalize : ∀ c ∈ V, c ≠ 0 → normalize c ∈ M.target)
    (hrealize : ∀ c, 0 < total c → normalize c ∈ M.target → c ∈ V)
    (c : Space ι) (hc : c ∉ V) :
    (∃ i, c i < 0) ∨ ∃ k,
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun i => c i) (enumeratedForm M k) < 0 := by
  first
  | have h := (countable_coefficient_characterization M V hzero hnonneg hnormalize hrealize c).not.mp hc
    push_neg at h
    by_cases hn : ∀ i, 0 ≤ c i
    · exact Or.inr (h hn)
    · exact Or.inl (by simpa only [not_forall, not_le] using hn)

end DiagonalVolumePolynomials.QuadraticSeparation
end -- closes the original EOF section from source line 13
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/quadratic_separation.lean -/

/- BEGIN SOURCE: volume_polynomials/rational_coefficient_nets.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Certified computable finite nets of actual volume-polynomial coefficients

The finite list of rational hull tuples is evaluated by the terminating
rational box-volume algorithm. Exact interpolation gives rational coefficient
centers. The explicit Hausdorff coefficient modulus supplies the uniform
covering bound, while every center is close to an actual bounded realization.
This constructs the geometric/computational Model required by Section 8.
-/

open Set Filter Metric
open scoped BigOperators Topology

namespace DiagonalVolumePolynomials.RationalCoefficientNets

open RationalHulls

def samplingTolerance (k : ℕ) : ℚ := 1 / ((k : ℚ) + 1)

theorem samplingTolerance_pos (k : ℕ) : 0 < samplingTolerance k := by
  first
  | unfold samplingTolerance
    positivity

def gridMultiplier (n d : ℕ) : ℕ := ⌈interpolationWeightBound n d⌉₊ + 1

def resolution (n d k : ℕ) : ℕ := gridMultiplier n d * (k + 1)

theorem gridMultiplier_pos (n d : ℕ) : 0 < gridMultiplier n d := by
  first
  | unfold gridMultiplier
    omega

theorem weightBound_le_gridMultiplier (n d : ℕ) :
    interpolationWeightBound n d ≤ (gridMultiplier n d : ℚ) := by
  first
  | exact (Nat.le_ceil _).trans (by simp [gridMultiplier])

theorem resolution_bounds (n d k : ℕ) :
    1 / ((resolution n d k : ℝ) + 1) ≤ (samplingTolerance k : ℝ) ∧
      (1 / ((resolution n d k : ℝ) + 1)) * (interpolationWeightBound n d : ℝ) ≤ 1 := by
  first
  | have hA : (1 : ℝ) ≤ gridMultiplier n d := by exact_mod_cast gridMultiplier_pos n d
    have hT : (interpolationWeightBound n d : ℝ) ≤ gridMultiplier n d := by
      exact_mod_cast weightBound_le_gridMultiplier n d
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
    have hres : (resolution n d k : ℝ) + 1 =
        (gridMultiplier n d : ℝ) * ((k : ℝ) + 1) + 1 := by simp [resolution]
    have hd : 0 < (resolution n d k : ℝ) + 1 := by positivity
    constructor
    · simp only [samplingTolerance, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
      apply one_div_le_one_div_of_le (by positivity)
      rw [hres]
      nlinarith
    · rw [one_div, inv_mul_eq_div, div_le_one hd]
      rw [hres]
      nlinarith

def coordinateBudget (n d R : ℕ) : ℚ :=
  coefficientExtractionBound n d + coefficientModulus n d (R : ℚ) + 1

theorem coefficientModulus_nonneg (n d R : ℕ) : 0 ≤ coefficientModulus n d (R : ℚ) := by
  first
  | have hT : 0 ≤ interpolationWeightBound n d := (interpolationWeightBound_pos n d).le
    unfold coefficientModulus
    exact mul_nonneg (mul_nonneg (coefficientExtractionBound_nonneg n d)
      (interpolationWeightBound_pos n d).le) (by positivity)

theorem coordinateBudget_pos (n d R : ℕ) : 0 < coordinateBudget n d R := by
  first
  | have hE := coefficientExtractionBound_nonneg n d
    have hC := coefficientModulus_nonneg n d R
    unfold coordinateBudget
    linarith

def netError (n d R k : ℕ) : ℚ :=
  (Fintype.card (MultiIndex n d) + 1) * coordinateBudget n d R * samplingTolerance k

def coefficientNet (n d R k : ℕ) : Finset (MultiIndex n d → ℚ) :=
  ((candidateTuples n d R (resolution n d k)).map
    (fun L => approximateCoefficients L (samplingTolerance k) (samplingTolerance_pos k))).toFinset

def boundedTarget (n d R : ℕ) : Set (QuadraticSeparation.Space (MultiIndex n d)) :=
  WithLp.toLp 2 '' boundedVolumeLocus n d
    (Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ)))

theorem isCompact_boundedTarget (n d R : ℕ) : IsCompact (boundedTarget n d R) := by
  first
  | apply (isCompact_boundedVolumeLocus n d isCompact_Icc).image
    exact PiLp.continuous_toLp 2 _

theorem norm_le_sum_abs {ι : Type*} [Fintype ι] (x : QuadraticSeparation.Space ι) :
    ‖x‖ ≤ ∑ i, |x i| := by
  first
  | apply (sq_le_sq₀ (norm_nonneg x) (Finset.sum_nonneg fun i _ => abs_nonneg (x i))).mp
    rw [QuadraticSeparation.real_norm_sq_eq]
    simpa only [sq_abs] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |x i|)
        (fun i _ => abs_nonneg (x i)))

theorem dist_le_card_mul {ι : Type*} [Fintype ι] (x y : QuadraticSeparation.Space ι)
    {δ : ℝ} (h : ∀ i, |x i - y i| ≤ δ) : dist x y ≤ Fintype.card ι * δ := by
  first
  | rw [dist_eq_norm]
    apply (norm_le_sum_abs (x - y)).trans
    calc
      _ ≤ ∑ _i : ι, δ := Finset.sum_le_sum (fun i _ => h i)
      _ = Fintype.card ι * δ := by simp

theorem budget_to_netError {n d R k : ℕ}
    {x y : QuadraticSeparation.Space (MultiIndex n d)}
    (h : ∀ α, |x α - y α| ≤ (coordinateBudget n d R : ℝ) * (samplingTolerance k : ℝ)) :
    dist x y ≤ (netError n d R k : ℝ) := by
  first
  | apply (dist_le_card_mul x y h).trans
    simp only [netError, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
    have hB : 0 ≤ (coordinateBudget n d R : ℝ) := by
      exact_mod_cast (coordinateBudget_pos n d R).le
    have he : 0 ≤ (samplingTolerance k : ℝ) := by exact_mod_cast (samplingTolerance_pos k).le
    nlinarith

theorem coefficientNet_near (n d R k : ℕ) (q : MultiIndex n d → ℚ)
    (hq : q ∈ coefficientNet n d R k) :
    ∃ c ∈ boundedTarget n d R,
      dist (QuadraticSeparation.ofRat q) c ≤ (netError n d R k : ℝ) := by
  first
  | obtain ⟨L, hL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    have hLi := (mem_candidateTuples L).mp hL
    have hL0 : ∀ i, 0 ∈ L i := fun i => ((mem_candidates (L i)).mp (hLi i)).2
    let K : Fin n → Body d := fun i => body (L i) (hL0 i)
    obtain ⟨c, hc⟩ := exists_volume_polynomial K
    refine ⟨WithLp.toLp 2 c, ⟨c, ⟨K, ?_, hc⟩, rfl⟩, ?_⟩
    · intro i
      exact ⟨zero_mem_body (L i) (hL0 i), candidate_bounded (L i) (hLi i)⟩
    · apply budget_to_netError
      intro α
      have ha := approximateCoefficients_correct L hL0 hc (samplingTolerance k)
        (samplingTolerance_pos k) α
      apply ha.trans
      apply mul_le_mul_of_nonneg_right _ (by exact_mod_cast (samplingTolerance_pos k).le)
      have hC : 0 ≤ (coefficientModulus n d (R : ℚ) : ℝ) := by
        exact_mod_cast coefficientModulus_nonneg n d R
      simp only [coordinateBudget, Rat.cast_add, Rat.cast_one]
      linarith

theorem coefficientNet_covers (n d R k : ℕ)
    (c : QuadraticSeparation.Space (MultiIndex n d)) (hc : c ∈ boundedTarget n d R) :
    ∃ q ∈ coefficientNet n d R k, dist c (QuadraticSeparation.ofRat q) ≤ (netError n d R k : ℝ) := by
  first
  | classical
    obtain ⟨c', ⟨K, hK, hc'⟩, rfl⟩ := hc
    choose L hL hdist using fun i => exists_candidate_near (R := R)
      (k := resolution n d k) (K i) (hK i).1 (hK i).2
    have hL0 : ∀ i, 0 ∈ L i := fun i => ((mem_candidates (L i)).mp (hL i)).2
    let P : Fin n → Body d := fun i => body (L i) (hL0 i)
    obtain ⟨cP, hcP⟩ := exists_volume_polynomial P
    let q := approximateCoefficients L (samplingTolerance k) (samplingTolerance_pos k)
    refine ⟨q, List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨L, (mem_candidateTuples L).mpr hL, rfl⟩), ?_⟩
    apply budget_to_netError
    intro α
    have hgeom := hc'.coefficient_sub_le_of_dist_le hcP (R : ℚ) (by positivity)
      (fun i => (hK i).2) (fun i => candidate_bounded (L i) (hL i))
      (by positivity : 0 ≤ 1 / ((resolution n d k : ℝ) + 1))
      (resolution_bounds n d k).2 hdist α
    have happ := approximateCoefficients_correct L hL0 hcP (samplingTolerance k)
      (samplingTolerance_pos k) α
    have hC : 0 ≤ (coefficientModulus n d (R : ℚ) : ℝ) := by
      exact_mod_cast coefficientModulus_nonneg n d R
    have hgeom' : |c' α - cP α| ≤
        (samplingTolerance k : ℝ) * (coefficientModulus n d (R : ℚ) : ℝ) :=
      hgeom.trans (mul_le_mul_of_nonneg_right (resolution_bounds n d k).1 hC)
    have htri := abs_sub_le (c' α) (cP α) (q α : ℝ)
    rw [abs_sub_comm (cP α) (q α : ℝ)] at htri
    change |c' α - (q α : ℝ)| ≤ _
    have he : 0 ≤ (samplingTolerance k : ℝ) := by exact_mod_cast (samplingTolerance_pos k).le
    simp only [coordinateBudget, Rat.cast_add, Rat.cast_one]
    dsimp [q] at htri ⊢
    nlinarith

/-- The complete finite-net input, with its rational data executable and its
geometric meaning proved for actual compact convex bodies. -/
def model (n d R : ℕ) : QuadraticSeparation.Model (MultiIndex n d) where
  target := boundedTarget n d R
  closed := (isCompact_boundedTarget n d R).isClosed
  net := coefficientNet n d R
  error := netError n d R
  error_nonneg := by
    first
    | intro k
      exact mul_nonneg (mul_nonneg (by positivity) (coordinateBudget_pos n d R).le)
        (samplingTolerance_pos k).le
  error_tendsto := by
    first
    | have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (((Fintype.card (MultiIndex n d) : ℝ) + 1) * (coordinateBudget n d R : ℝ))
      simpa only [netError, samplingTolerance, Rat.cast_mul, Rat.cast_add, Rat.cast_div,
        Rat.cast_natCast, Rat.cast_one, mul_zero] using h
  net_near := coefficientNet_near n d R
  covers := coefficientNet_covers n d R

end DiagonalVolumePolynomials.RationalCoefficientNets
end -- closes the original EOF section from source line 10
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/rational_coefficient_nets.lean -/

/- BEGIN SOURCE: volume_polynomials/enumerated_quadratic_matrices.lean -/
section

@[expose] public section

set_option autoImplicit false

/-!
# Executable coefficients of the enumerated quadratic forms

The enumerator returns a rational matrix, using only rational arithmetic and
the finite rational admission test. Its specification is proved equal to the
semantic polynomial enumerator. Thus no polynomial implementation is needed
to compute the actual coefficients of the certificates.
-/

open scoped BigOperators

namespace DiagonalVolumePolynomials.QuadraticSeparation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Encodable ι]

def enumeratedRationalMatrix (M : Model ι) (k : ℕ) : ι → ι → ℚ :=
  match enumeratedCertificate M k with
  | none => fun _ _ => 0
  | some (a, r, _) => rationalMatrix a r

/-- Exact agreement of the executable rational coefficients and the
homogeneous polynomial used in the mathematical characterization. -/
theorem enumeratedRationalMatrix_eval (M : Model ι) (k : ℕ) (c : Space ι) :
    (∑ i, ∑ j, (enumeratedRationalMatrix M k i j : ℝ) * c i * c j) =
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun i => c i) (enumeratedForm M k) := by
  first
  | cases hd : Encodable.decode (α := CertificateIndex ι) k with
    | none => simp [enumeratedRationalMatrix, enumeratedCertificate, enumeratedForm, hd]
    | some z =>
        obtain ⟨a, r, m⟩ := z
        by_cases ha : M.Admitted a r m
        · simp only [enumeratedRationalMatrix, enumeratedCertificate, enumeratedForm,
            hd, if_pos ha, eval_rationalForm]
          exact (quadratic_eq_matrix a r c).symm
        · simp [enumeratedRationalMatrix, enumeratedCertificate, enumeratedForm, hd, ha]

theorem enumeratedRationalMatrix_encode (M : Model ι)
    (a : ι → ℚ) (r : ℚ) (m : ℕ) (h : M.Admitted a r m) :
    enumeratedRationalMatrix M (Encodable.encode (a, r, m)) = rationalMatrix a r := by
  first
  | rw [enumeratedRationalMatrix, enumeratedCertificate_encode M a r m h]

/-- The complete abstract criterion with a literally executable rational
matrix at every natural-number index. Geometry must supply the model and the
four stated identifications before this is applied to a volume locus. -/
theorem countable_matrix_characterization
    (M : Model ι) (V : Set (Space ι))
    (hzero : (0 : Space ι) ∈ V)
    (hnonneg : ∀ c ∈ V, ∀ i, 0 ≤ c i)
    (hnormalize : ∀ c ∈ V, c ≠ 0 → normalize c ∈ M.target)
    (hrealize : ∀ c, 0 < total c → normalize c ∈ M.target → c ∈ V)
    (c : Space ι) :
    c ∈ V ↔ (∀ i, 0 ≤ c i) ∧ ∀ k : ℕ,
      0 ≤ ∑ i, ∑ j, (enumeratedRationalMatrix M k i j : ℝ) * c i * c j := by
  first
  | simp only [enumeratedRationalMatrix_eval]
    exact countable_coefficient_characterization M V hzero hnonneg hnormalize hrealize c

end DiagonalVolumePolynomials.QuadraticSeparation
end -- closes the original EOF section from source line 4
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/enumerated_quadratic_matrices.lean -/

/- BEGIN SOURCE: volume_polynomials/main_quadratic_characterization.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# The rational quadratic characterization

This file connects the certified executable finite nets to the literal
volume-polynomial realization locus. The normalization is the proved affine
normalization of actual convex bodies, and nonnegativity comes from the full
volume-polynomial existence theorem. No geometric or computational premise
is added to the final characterization.
-/

open Set
open scoped BigOperators Pointwise

namespace DiagonalVolumePolynomials

theorem normalized_mem_explicit_boundedLocus {n d : ℕ} (hd : 0 < d)
    {c : Coefficients n d} (hc : c ∈ VolumeLocus n d) (hs : 0 < ∑ α, c α) :
    (∑ α, c α)⁻¹ • c ∈ boundedVolumeLocus n d
      (Icc (fun _ => -(d : ℝ)) (fun _ => (d : ℝ))) := by
  first
  | have hn := smul_mem_volumeLocus hd hc (inv_nonneg.mpr hs.le)
    obtain ⟨K, hK⟩ := hn
    have hsum : ∑ α, ((∑ β, c β)⁻¹ • c) α = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
    have hvol : bodyVolume (∑ i, K i) = 1 := hK.sum_coefficients.symm.trans hsum
    obtain ⟨g, p, hg, hp, h0, hbox⟩ := explicit_normalization hd K hvol
    let L : Fin n → Body d := fun i => mapBody g (translateBody (-p i) (K i))
    have hL : Realizes L ((∑ α, c α)⁻¹ • c) :=
      (hK.translate (fun i => -p i)).map_of_abs_det_one g hg
    refine ⟨L, ?_, hL⟩
    intro i
    exact ⟨h0 i, fun x hx => hbox (body_le_sum_of_zero_mem L h0 i hx)⟩

namespace Main

open QuadraticSeparation

/-- At every natural-number index this returns the actual rational
coefficients of a homogeneous quadratic form. -/
def volumeInequalityMatrix (n d k : ℕ) : MultiIndex n d → MultiIndex n d → ℚ :=
  enumeratedRationalMatrix (RationalCoefficientNets.model n d d) k

/-- The equivalent semantic multivariate polynomial. Its matrix coefficients
are given by the executable definition above. -/
noncomputable def volumeInequalityPolynomial (n d k : ℕ) : MvPolynomial (MultiIndex n d) ℚ :=
  enumeratedForm (RationalCoefficientNets.model n d d) k

theorem volumeInequalityPolynomial_homogeneous (n d k : ℕ) :
    (volumeInequalityPolynomial n d k).IsHomogeneous 2 :=
  enumeratedForm_isHomogeneous _ _

theorem volumeInequalityMatrix_eval (n d k : ℕ) (c : Coefficients n d) :
    (∑ α, ∑ β, (volumeInequalityMatrix n d k α β : ℝ) * c α * c β) =
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) c (volumeInequalityPolynomial n d k) :=
  enumeratedRationalMatrix_eval _ _ (WithLp.toLp 2 c)

/-- Theorem 1.3, in executable rational-matrix form, for every number of
bodies and every positive ambient dimension. Every coefficient, every real
nonnegative Minkowski weight, and every realization is retained. -/
theorem volumeLocus_iff_countableQuadratics (n d : ℕ) (hd : 0 < d)
    (c : Coefficients n d) :
    c ∈ VolumeLocus n d ↔
      (∀ α, 0 ≤ c α) ∧ ∀ k : ℕ,
        0 ≤ ∑ α, ∑ β, (volumeInequalityMatrix n d k α β : ℝ) * c α * c β := by
  first
  | let V : Set (QuadraticSeparation.Space (MultiIndex n d)) :=
      {x | WithLp.ofLp x ∈ VolumeLocus n d}
    have hzero : (0 : QuadraticSeparation.Space (MultiIndex n d)) ∈ V :=
      zero_mem_volumeLocus hd
    have hnonneg : ∀ x ∈ V, ∀ α, 0 ≤ x α := by
      intro x hx α
      obtain ⟨K, hK⟩ := hx
      exact hK.coefficients_nonnegative α
    have hnormalize : ∀ x ∈ V, x ≠ 0 →
        normalize x ∈ (RationalCoefficientNets.model n d d).target := by
      intro x hx hx0
      have hs : 0 < total x := total_pos (hnonneg x hx) hx0
      have h := normalized_mem_explicit_boundedLocus hd hx hs
      exact ⟨(total x)⁻¹ • WithLp.ofLp x, h, rfl⟩
    have hrealize : ∀ x, 0 < total x →
        normalize x ∈ (RationalCoefficientNets.model n d d).target → x ∈ V := by
      intro x hs hx
      obtain ⟨y, hy, hyeq⟩ := hx
      have hnorm : WithLp.ofLp (normalize x) ∈ VolumeLocus n d := by
        rw [← hyeq]
        exact boundedVolumeLocus_subset n d _ hy
      have h := smul_mem_volumeLocus hd hnorm hs.le
      change (total x) • ((total x)⁻¹ • WithLp.ofLp x) ∈ VolumeLocus n d at h
      change WithLp.ofLp x ∈ VolumeLocus n d
      simpa only [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] using h
    exact countable_matrix_characterization (RationalCoefficientNets.model n d d)
      V hzero hnonneg hnormalize hrealize (WithLp.toLp 2 c)

/-- The original polynomial formulation of the same exact characterization. -/
theorem volumeLocus_iff_enumeratedPolynomials (n d : ℕ) (hd : 0 < d)
    (c : Coefficients n d) :
    c ∈ VolumeLocus n d ↔
      (∀ α, 0 ≤ c α) ∧ ∀ k : ℕ,
        0 ≤ MvPolynomial.eval₂ (algebraMap ℚ ℝ) c (volumeInequalityPolynomial n d k) := by
  first
  | rw [volumeLocus_iff_countableQuadratics n d hd]
    simp only [volumeInequalityMatrix_eval]

/-- The complete countable homogeneous rational quadratic family in Theorem 1.3.
Its actual rational coefficients are computed by `volumeInequalityMatrix`. -/
theorem countable_characterization (n d : ℕ) (hd : 0 < d) :
    (∀ k, (volumeInequalityPolynomial n d k).IsHomogeneous 2) ∧
      ∀ c : Coefficients n d, c ∈ VolumeLocus n d ↔
        (∀ α, 0 ≤ c α) ∧ ∀ k : ℕ,
          0 ≤ MvPolynomial.eval₂ (algebraMap ℚ ℝ) c (volumeInequalityPolynomial n d k) :=
  ⟨volumeInequalityPolynomial_homogeneous n d,
    volumeLocus_iff_enumeratedPolynomials n d hd⟩

end Main
end DiagonalVolumePolynomials
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/main_quadratic_characterization.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/core.lean -/
section


@[expose] public section

/-!
# The compact section of geometric mixed-volume rays

The imported volume-polynomial development defines `Realizes K c` by equality with
Lebesgue volume of the weighted Minkowski sum, for all nonnegative real weights.
Here the coordinates of the section are the mixed entries, before multinomial factors.
-/

open Set
open scoped BigOperators

namespace Diagonal.Geometry

open DiagonalVolumePolynomials

/-- Number of ordered lists of labels with the multiplicities prescribed by `α`. -/
def multiplicity {n d : ℕ} (α : MultiIndex n d) : ℕ :=
  Nat.multinomial Finset.univ (fun i => (α.val i : ℕ))

theorem multiplicity_pos {n d : ℕ} (α : MultiIndex n d) :
    0 < multiplicity α := Nat.multinomial_pos _ _

/-- Turn raw mixed volumes into ordinary monomial coefficients. -/
def ordinary {n d : ℕ} (v : Coefficients n d) : Coefficients n d :=
  fun α => (multiplicity α : ℝ) * v α

@[simp] theorem ordinary_zero (n d : ℕ) : ordinary (0 : Coefficients n d) = 0 := by
  funext α
  simp [ordinary]

def mixedLocus (n d : ℕ) : Set (Coefficients n d) :=
  ordinary ⁻¹' VolumeLocus n d

theorem mem_mixedLocus {n d : ℕ} {v : Coefficients n d} :
    v ∈ mixedLocus n d ↔ ∃ K : Fin n → Body d, Realizes K (ordinary v) :=
  Iff.rfl

theorem mixedLocus_nonneg {n d : ℕ} {v : Coefficients n d} (hv : v ∈ mixedLocus n d)
    (α : MultiIndex n d) : 0 ≤ v α := by
  have h := volumeLocus_coefficients_nonnegative hv α
  have hp : (0 : ℝ) < multiplicity α := by exact_mod_cast multiplicity_pos α
  exact nonneg_of_mul_nonneg_right h hp

theorem isClosed_mixedLocus (n d : ℕ) (hd : 0 < d) : IsClosed (mixedLocus n d) :=
  (isClosed_volumeLocus n d hd).preimage (by unfold ordinary; fun_prop)

theorem zero_mem_mixedLocus (n d : ℕ) (hd : 0 < d) : 0 ∈ mixedLocus n d := by
  change ordinary (0 : Coefficients n d) ∈ VolumeLocus n d
  rw [ordinary_zero]
  exact zero_mem_volumeLocus hd

theorem ordinary_smul {n d : ℕ} (a : ℝ) (v : Coefficients n d) :
    ordinary (a • v) = a • ordinary v := by
  funext α
  simp only [ordinary, Pi.smul_apply, smul_eq_mul]
  ring

theorem smul_mem_mixedLocus {n d : ℕ} (hd : 0 < d) {v : Coefficients n d}
    (hv : v ∈ mixedLocus n d) {a : ℝ} (ha : 0 ≤ a) : a • v ∈ mixedLocus n d := by
  change ordinary (a • v) ∈ VolumeLocus n d
  rw [ordinary_smul]
  exact smul_mem_volumeLocus hd hv ha

/-- The projective section obtained by taking the sum of *mixed* entries to be one. -/
def mixedSlice (n d : ℕ) : Set (Coefficients n d) :=
  {v | v ∈ mixedLocus n d ∧ ∑ α, v α = 1}

theorem mixedSlice_nonneg {n d : ℕ} {v : Coefficients n d} (hv : v ∈ mixedSlice n d)
    (α : MultiIndex n d) : 0 ≤ v α := mixedLocus_nonneg hv.1 α

theorem mixedSlice_sum {n d : ℕ} {v : Coefficients n d} (hv : v ∈ mixedSlice n d) :
    ∑ α, v α = 1 := hv.2

theorem isCompact_mixedSlice (n d : ℕ) (hd : 0 < d) : IsCompact (mixedSlice n d) := by
  apply IsCompact.of_isClosed_subset (s := Set.Icc (0 : Coefficients n d) 1) isCompact_Icc
  · exact (isClosed_mixedLocus n d hd).inter
      (isClosed_eq (continuous_coefficientSum n d) continuous_const)
  · intro v hv
    refine ⟨fun α => mixedSlice_nonneg hv α, fun α => ?_⟩
    change v α ≤ 1
    rw [← mixedSlice_sum hv]
    exact Finset.single_le_sum (f := v) (fun i _ => mixedSlice_nonneg hv i) (Finset.mem_univ α)

theorem sum_pos_of_nonzero {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hn : ∀ i, 0 ≤ v i) (hv : v ≠ 0) : 0 < ∑ i, v i := by
  classical
  by_contra! h
  have he := le_antisymm h (Finset.sum_nonneg fun i _ => hn i)
  apply hv
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp he i (Finset.mem_univ _)

theorem normalized_mem_mixedSlice {n d : ℕ} (hd : 0 < d) {v : Coefficients n d}
    (hv : v ∈ mixedLocus n d) (hs : 0 < ∑ α, v α) :
    (∑ α, v α)⁻¹ • v ∈ mixedSlice n d := by
  refine ⟨smul_mem_mixedLocus hd hv (inv_nonneg.mpr hs.le), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']

theorem mixedSlice_nonempty (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    (mixedSlice n d).Nonempty := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let K : Fin n → Body d := fun j => if i = j then unitCube d else 0
  obtain ⟨c, hc⟩ := exists_volume_polynomial K
  have hsum : ∑ α, c α = 1 := by
    rw [hc.sum_coefficients]
    simp [K]
  let v : Coefficients n d := fun α => c α / (multiplicity α : ℝ)
  have he : ordinary v = c := by
    funext α
    have hp : (multiplicity α : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos α).ne'
    change (multiplicity α : ℝ) * (c α / (multiplicity α : ℝ)) = c α
    field_simp
  have hv : v ∈ mixedLocus n d := by
    change ordinary v ∈ VolumeLocus n d
    rw [he]
    exact ⟨K, hc⟩
  have hv0 : v ≠ 0 := by
    intro hz
    have hcz : c = 0 := by simpa [hz] using he.symm
    simp [hcz] at hsum
  exact ⟨_, normalized_mem_mixedSlice hd hv (sum_pos_of_nonzero (mixedLocus_nonneg hv) hv0)⟩

end Diagonal.Geometry
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/core.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/separation.lean -/
section


@[expose] public section

/-! # Diagonal separation on a normalized coefficient cone

On the slice where the coordinates sum to one, a rank-one-over-diagonal
Rayleigh quotient with full numerator is the reciprocal of its diagonal
energy. Rational positive diagonal energies detect every point outside a
compact normalized locus, including points with some zero coordinates. -/

namespace Diagonal.Separation

variable {ι : Type*} [Fintype ι]

/-- The diagonal quadratic form with the indicated real weights. -/
def energy (w x : ι → ℝ) : ℝ := ∑ i, w i * (x i)^2

/-- Each positive rational diagonal energy is at least its infimum on the
locus. For a compact nonempty locus the infimum is attained. -/
def passes (S : Set (ι → ℝ)) (x : ι → ℝ) : Prop :=
  ∀ w : ι → ℚ, (∀ i, 0 < w i) →
    ∃ y ∈ S, energy (fun i => (w i : ℝ)) y ≤ energy (fun i => (w i : ℝ)) x

private def sqError (x y : ι → ℝ) : ℝ := ∑ i, (y i - x i)^2

private lemma sqError_pos {x y : ι → ℝ} (h : y ≠ x) : 0 < sqError x y := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
    by_contra! h'
    exact h (funext h')
  have hle : (y i - x i)^2 ≤ sqError x y :=
    Finset.single_le_sum (f := fun j => (y j - x j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hi)) hle

private lemma reciprocal_identity (b z : ι → ℝ) (hb : ∀ i, 0 < b i) :
    (∑ i, (z i - b i)^2 / b i) =
      energy (fun i => (b i)⁻¹) z - 2 * (∑ i, z i) + ∑ i, b i := by
  unfold energy
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [ne_of_gt (hb i)]
  ring

/-- A point passing every rational test can be approximated in squared
Euclidean distance at any prescribed tolerance. Upper rational rounding
keeps all reciprocal weights finite at zero coordinates. -/
private lemma approximate_of_passes {S : Set (ι → ℝ)} {x : ι → ℝ}
    (hS_sum : ∀ y ∈ S, ∑ i, y i = 1)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (hp : passes S x) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ y ∈ S, sqError x y ≤ 6 * (Fintype.card ι : ℝ) * η := by
  classical
  have hchoice (i : ι) : ∃ q : ℚ, x i < (q : ℝ) ∧ (q : ℝ) < x i + η :=
    exists_rat_btwn (lt_add_of_pos_right _ hη)
  choose q hlo hhi using hchoice
  let b : ι → ℝ := fun i => (q i : ℝ)
  have hlo' (i) : x i ≤ b i := (hlo i).le
  have hhi' (i) : b i ≤ x i + η := (hhi i).le
  have hb (i) : 0 < b i := lt_of_le_of_lt (hx_nonneg i) (hlo i)
  have hx₁ (i) : x i ≤ 1 := by
    rw [← hx_sum]
    exact Finset.single_le_sum (f := x) (fun j _ => hx_nonneg j) (Finset.mem_univ i)
  have hb₂ (i) : b i ≤ 2 := by linarith [hhi' i, hx₁ i]
  obtain ⟨y, hy, henergy⟩ := hp (fun i => (q i)⁻¹) (by
    intro i
    apply inv_pos.mpr
    have h : (0 : ℝ) < (q i : ℝ) := hb i
    exact_mod_cast h)
  have henergy' : energy (fun i => (b i)⁻¹) y ≤ energy (fun i => (b i)⁻¹) x := by
    simpa [b] using henergy
  have hcompare : (∑ i, (y i - b i)^2 / b i) ≤ ∑ i, (x i - b i)^2 / b i := by
    rw [reciprocal_identity b y hb, reciprocal_identity b x hb, hS_sum y hy, hx_sum]
    linarith
  have hweight (i) : (x i - b i)^2 / b i ≤ η := by
    apply le_trans _ (show b i - x i ≤ η by linarith [hhi' i])
    apply (div_le_iff₀ (hb i)).2
    nlinarith [mul_nonneg (hx_nonneg i) (sub_nonneg.mpr (hlo' i))]
  have hbound : (∑ i, (y i - b i)^2 / b i) ≤ (Fintype.card ι : ℝ) * η := by
    calc
      _ ≤ ∑ i, (x i - b i)^2 / b i := hcompare
      _ ≤ ∑ _i : ι, η := Finset.sum_le_sum (fun i _ => hweight i)
      _ = _ := by simp
  have hxerr (i) : (x i - b i)^2 ≤ η := by
    have h₀ : 0 ≤ b i - x i := sub_nonneg.mpr (hlo' i)
    have h₁ : b i - x i ≤ η := by linarith [hhi' i]
    nlinarith [mul_nonneg h₀ (show 0 ≤ 1 - (b i - x i) by linarith)]
  have hyerr (i) : (y i - b i)^2 ≤ 2 * ((y i - b i)^2 / b i) := by
    have h₀ : 0 ≤ (y i - b i)^2 / b i := div_nonneg (sq_nonneg _) (hb i).le
    calc
      _ = ((y i - b i)^2 / b i) * b i := (div_mul_cancel₀ _ (ne_of_gt (hb i))).symm
      _ ≤ ((y i - b i)^2 / b i) * 2 := mul_le_mul_of_nonneg_left (hb₂ i) h₀
      _ = _ := mul_comm _ _
  refine ⟨y, hy, ?_⟩
  calc
    sqError x y ≤ ∑ i, (4 * ((y i - b i)^2 / b i) + 2 * η) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [sq_nonneg (y i - b i + (x i - b i)), hxerr i, hyerr i]
    _ = 4 * (∑ i, (y i - b i)^2 / b i) + (Fintype.card ι : ℝ) * (2 * η) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ ≤ _ := by linarith

/-- Rational diagonal energies characterize any compact locus of normalized
nonnegative arrays. The full numerator equals one on this slice. -/
theorem mem_iff_passes {S : Set (ι → ℝ)} {x : ι → ℝ}
    (hcompact : IsCompact S) (_hS_nonneg : ∀ y ∈ S, ∀ i, 0 ≤ y i)
    (hS_sum : ∀ y ∈ S, ∑ i, y i = 1)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) :
    x ∈ S ↔ passes S x := by
  classical
  constructor
  · intro hx w _
    exact ⟨x, hx, le_rfl⟩
  · intro hp
    obtain ⟨y, hy, _⟩ := hp (fun _ => 1) (fun _ => by decide)
    have hcont : Continuous (sqError x) := by
      unfold sqError
      fun_prop
    obtain ⟨z, hz, hmin⟩ := hcompact.exists_isMinOn ⟨y, hy⟩ hcont.continuousOn
    by_contra hnot
    have hδ : 0 < sqError x z := sqError_pos (fun h => hnot (h ▸ hz))
    let N : ℝ := Fintype.card ι
    let η := min 1 (sqError x z / (12 * (N + 1)))
    have hN : 0 ≤ N := by dsimp [N]; positivity
    have hden : 0 < 12 * (N + 1) := by linarith
    have hη : 0 < η := lt_min (by norm_num) (div_pos hδ hden)
    have hη₁ : η ≤ 1 := min_le_left _ _
    have hsmall : η * (12 * (N + 1)) ≤ sqError x z :=
      (le_div_iff₀ hden).mp (min_le_right _ _)
    obtain ⟨v, hv, hdist⟩ := approximate_of_passes hS_sum hx_nonneg hx_sum hp hη hη₁
    have hlower : sqError x z ≤ sqError x v := hmin hv
    change sqError x v ≤ 6 * N * η at hdist
    nlinarith [mul_nonneg hN hη.le]

/-- A nonmember violates a homogeneous diagonal quadratic with positive
rational weights and coefficient. The inequality is valid on the entire
compact locus. -/
theorem exists_rational_diagonal_separator {S : Set (ι → ℝ)} {x : ι → ℝ}
    (hcompact : IsCompact S) (hne : S.Nonempty)
    (hS_nonneg : ∀ y ∈ S, ∀ i, 0 ≤ y i) (hS_sum : ∀ y ∈ S, ∑ i, y i = 1)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) (hout : x ∉ S) :
    ∃ (w : ι → ℚ) (c : ℚ), (∀ i, 0 < w i) ∧ 0 < c ∧
      (∀ y ∈ S, (∑ i, y i)^2 ≤ (c : ℝ) * energy (fun i => (w i : ℝ)) y) ∧
      (c : ℝ) * energy (fun i => (w i : ℝ)) x < (∑ i, x i)^2 := by
  classical
  have hn := (mem_iff_passes hcompact hS_nonneg hS_sum hx_nonneg hx_sum).not.mp hout
  unfold passes at hn
  push Not at hn
  obtain ⟨w, hw, hgap⟩ := hn
  let W : ι → ℝ := fun i => (w i : ℝ)
  have hc : Continuous (energy W) := by unfold energy; fun_prop
  obtain ⟨z, hz, hzmin⟩ := hcompact.exists_isMinOn hne hc.continuousOn
  obtain ⟨r, hrx, hrz⟩ : ∃ r : ℚ, energy W x < (r : ℝ) ∧ (r : ℝ) < energy W z :=
    exists_rat_btwn (hgap z hz)
  have hnonneg : 0 ≤ energy W x := by
    unfold energy
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (show 0 ≤ W i by dsimp [W]; exact_mod_cast (hw i).le) (sq_nonneg _)
  have hr : (0 : ℝ) < r := lt_of_le_of_lt hnonneg hrx
  have hrq : 0 < r := by exact_mod_cast hr
  refine ⟨w, r⁻¹, hw, inv_pos.mpr hrq, ?_, ?_⟩
  · intro y hy
    rw [hS_sum y hy, one_pow, Rat.cast_inv, inv_mul_eq_div]
    exact (one_le_div hr).mpr (hrz.le.trans (hzmin hy))
  · rw [hx_sum, one_pow, Rat.cast_inv, inv_mul_eq_div]
    exact (div_lt_one hr).mpr hrx

/-- On the nonnegative unit-sum slice, positive rational full-numerator
diagonal inequalities valid throughout a compact nonempty set cut out that
set exactly. -/
theorem mem_iff_diagonal_inequalities {S : Set (ι → ℝ)} {x : ι → ℝ}
    (hcompact : IsCompact S) (hne : S.Nonempty)
    (hS_nonneg : ∀ y ∈ S, ∀ i, 0 ≤ y i) (hS_sum : ∀ y ∈ S, ∑ i, y i = 1)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) :
    x ∈ S ↔ ∀ (w : ι → ℚ) (c : ℚ), (∀ i, 0 < w i) → 0 < c →
      (∀ y ∈ S, (∑ i, y i)^2 ≤ (c : ℝ) * energy (fun i => (w i : ℝ)) y) →
      (∑ i, x i)^2 ≤ (c : ℝ) * energy (fun i => (w i : ℝ)) x := by
  constructor
  · exact fun hx _ _ _ _ h => h x hx
  · intro h
    by_contra hout
    obtain ⟨w, c, hw, hc, hvalid, hfail⟩ :=
      exists_rational_diagonal_separator hcompact hne hS_nonneg hS_sum hx_nonneg hx_sum hout
    exact hfail.not_ge (h w c hw hc hvalid)

end Diagonal.Separation
end -- closes the original EOF section from source line 12
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/separation.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry.lean -/
section


@[expose] public section

/-!
# Sharp quadratic inequalities for the mixed volumes of actual convex bodies

The constant is an extremum over the section of the geometric realization cone.
The proof of sufficiency uses only the full numerator, via rational diagonal
separation. The arbitrary numerators give the remaining sharp inequalities.
-/

open Set DiagonalVolumePolynomials
open scoped BigOperators

noncomputable section

namespace Diagonal.Geometry

open Diagonal.Separation (energy)

/-- The selected numerator is written in raw mixed entries, without multinomial factors. -/
def ratio {ι : Type*} [Fintype ι] (J : Finset ι) (w v : ι → ℝ) : ℝ :=
  (∑ i ∈ J, v i)^2 / energy w v

def sharpConstant (n d : ℕ) (J : Finset (MultiIndex n d)) (w : Coefficients n d) : ℝ :=
  sSup (ratio J w '' mixedSlice n d)

theorem energy_pos {ι : Type*} [Fintype ι] {w v : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hv : v ≠ 0) : 0 < energy w v := by
  classical
  have hex : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hw i) (sq_pos_of_ne_zero hi)⟩

theorem ne_zero_of_sum_one {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hs : ∑ i, x i = 1) : x ≠ 0 := by
  rintro rfl
  simp at hs

theorem continuousOn_ratio {n d : ℕ} (J : Finset (MultiIndex n d)) {w : Coefficients n d}
    (hw : ∀ α, 0 < w α) : ContinuousOn (ratio J w) (mixedSlice n d) := by
  apply ContinuousOn.div
  · exact (show Continuous (fun v : Coefficients n d => (∑ i ∈ J, v i)^2) by
      fun_prop).continuousOn
  · exact (show Continuous (energy w) by unfold energy; fun_prop).continuousOn
  · intro y hy
    exact (energy_pos hw (ne_zero_of_sum_one (mixedSlice_sum hy))).ne'

/-- The supremum defining every sharp constant is realized by a geometric array. -/
theorem sharpConstant_attained (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (J : Finset (MultiIndex n d)) {w : Coefficients n d} (hw : ∀ α, 0 < w α) :
    ∃ z ∈ mixedSlice n d, sharpConstant n d J w = ratio J w z ∧
      ∀ y ∈ mixedSlice n d, ratio J w y ≤ ratio J w z :=
  (isCompact_mixedSlice n d hd).exists_sSup_image_eq_and_ge
    (mixedSlice_nonempty n d hn hd) (continuousOn_ratio J hw)

theorem energy_smul {ι : Type*} [Fintype ι] (w v : ι → ℝ) (a : ℝ) :
    energy w (a • v) = a^2 * energy w v := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem ratio_smul {ι : Type*} [Fintype ι] (J : Finset ι) (w v : ι → ℝ)
    {a : ℝ} (ha : a ≠ 0) : ratio J w (a • v) = ratio J w v := by
  simp only [ratio, energy_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 ha)

/-- For strictly positive weights the genuine geometric arrays satisfy the sharp inequality. -/
theorem sharp_inequality {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {v : Coefficients n d} (hv : v ∈ mixedLocus n d) (J : Finset (MultiIndex n d))
    {w : Coefficients n d} (hw : ∀ α, 0 < w α) :
    (∑ α ∈ J, v α)^2 ≤ sharpConstant n d J w * energy w v := by
  by_cases hv0 : v = 0
  · simp [hv0, energy]
  have hs := sum_pos_of_nonzero (mixedLocus_nonneg hv) hv0
  have hnorm := normalized_mem_mixedSlice hd hv hs
  obtain ⟨z, _, hval, hmax⟩ := sharpConstant_attained n d hn hd J hw
  have hle := hmax _ hnorm
  rw [ratio_smul J w v (inv_ne_zero hs.ne'), ← hval] at hle
  exact (div_le_iff₀ (energy_pos hw hv0)).mp hle

private theorem normalized_passes_of_sharp {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {v : Coefficients n d} (hv : v ≠ 0) (hs : 0 < ∑ α, v α)
    (h : ∀ w : MultiIndex n d → ℚ, (∀ α, 0 < w α) →
      (∑ α, v α)^2 ≤ sharpConstant n d Finset.univ (fun α => (w α : ℝ)) *
        energy (fun α => (w α : ℝ)) v) :
    Diagonal.Separation.passes (mixedSlice n d) ((∑ α, v α)⁻¹ • v) := by
  intro w hw
  let W : Coefficients n d := fun α => (w α : ℝ)
  have hW (α) : 0 < W α := by
    change (0 : ℝ) < (w α : ℝ)
    exact_mod_cast hw α
  let x := (∑ α, v α)⁻¹ • v
  have hxsum : ∑ α, x α = 1 := by
    simp only [x, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
  have hxpos := energy_pos hW (ne_zero_of_sum_one hxsum)
  obtain ⟨z, hz, hval, _⟩ := sharpConstant_attained n d hn hd Finset.univ hW
  have hzsum := mixedSlice_sum hz
  have hzpos := energy_pos hW (ne_zero_of_sum_one hzsum)
  have hle : ratio Finset.univ W v ≤ sharpConstant n d Finset.univ W :=
    (div_le_iff₀ (energy_pos hW hv)).mpr (h w hw)
  have hratio : ratio Finset.univ W x ≤ ratio Finset.univ W z := by
    rw [show ratio Finset.univ W x = ratio Finset.univ W v from
      ratio_smul _ _ _ (inv_ne_zero hs.ne'), ← hval]
    exact hle
  simp only [ratio, hxsum, hzsum, one_pow] at hratio
  exact ⟨z, hz, (one_div_le_one_div hxpos hzpos).mp hratio⟩

/-- The full numerator alone suffices. This statement includes arrays on every coordinate
face and the zero array, with its point-body realization. -/
theorem mixedLocus_iff_full_sharp {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (v : Coefficients n d) :
    v ∈ mixedLocus n d ↔ (∀ α, 0 ≤ v α) ∧
      ∀ w : MultiIndex n d → ℚ, (∀ α, 0 < w α) →
        (∑ α, v α)^2 ≤ sharpConstant n d Finset.univ (fun α => (w α : ℝ)) *
          energy (fun α => (w α : ℝ)) v := by
  constructor
  · intro hv
    exact ⟨mixedLocus_nonneg hv, fun w hw =>
      sharp_inequality hn hd hv Finset.univ (fun α => by exact_mod_cast hw α)⟩
  · rintro ⟨hpos, hall⟩
    by_cases hz : v = 0
    · simpa [hz] using zero_mem_mixedLocus n d hd
    have hs := sum_pos_of_nonzero hpos hz
    have hp := normalized_passes_of_sharp hn hd hz hs hall
    have HX : (∑ α, v α)⁻¹ • v ∈ mixedSlice n d := by
      apply (Diagonal.Separation.mem_iff_passes (isCompact_mixedSlice n d hd)
        (fun _ hy => mixedSlice_nonneg hy) (fun _ hy => mixedSlice_sum hy) ?_ ?_).mpr hp
      · intro α
        exact mul_nonneg (inv_nonneg.mpr hs.le) (hpos α)
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
    have hv := smul_mem_mixedLocus hd HX.1 hs.le
    simpa only [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] using hv

/-- Finite subsets and positive rational diagonal weights characterize the literal volume
polynomial of a common tuple of compact convex bodies, in every positive dimension. -/
theorem realizes_iff_sharp_diagonals {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (v : Coefficients n d) :
    (∃ K : Fin n → Body d, Realizes K (ordinary v)) ↔ (∀ α, 0 ≤ v α) ∧
      ∀ (J : Finset (MultiIndex n d)) (w : MultiIndex n d → ℚ), (∀ α, 0 < w α) →
        (∑ α ∈ J, v α)^2 ≤ sharpConstant n d J (fun α => (w α : ℝ)) *
          energy (fun α => (w α : ℝ)) v := by
  change v ∈ mixedLocus n d ↔ _
  constructor
  · intro hv
    exact ⟨mixedLocus_nonneg hv, fun J w hw =>
      sharp_inequality hn hd hv J (fun α => by exact_mod_cast hw α)⟩
  · rintro ⟨hpos, h⟩
    exact (mixedLocus_iff_full_sharp hn hd v).mpr ⟨hpos, h Finset.univ⟩

end Diagonal.Geometry
end -- closes the original EOF section from source line 19
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/grid_bounds.lean -/
section


@[expose] public section

/-! # Multiplicative errors for diagonal Rayleigh quotients on lattice grids -/

open Filter
open scoped Topology

namespace Diagonal.GridBounds
open Diagonal.Separation (energy)

variable {ι : Type*} [Fintype ι]

/-- Selection and multinomial normalization are both absorbed into $\ell$. -/
def linearValue (ℓ p : ι → ℝ) : ℝ := ∑ i, ℓ i * p i

noncomputable def ratio (h ℓ p : ι → ℝ) : ℝ := (linearValue ℓ p)^2 / energy h p

noncomputable def maxWeight [Nonempty ι] (h : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty h

/-- The ceiling permits rational upper bounds when the input weights are rational. -/
noncomputable def errorCoefficient [Nonempty ι] (h : ι → ℝ) : ℕ :=
  ⌈Real.sqrt (maxWeight h * ∑ i, (h i)⁻¹)⌉₊

private lemma energy_nonneg (h p : ι → ℝ) (hh : ∀ i, 0 ≤ h i) : 0 ≤ energy h p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hh i) (sq_nonneg _)

private lemma sum_one_energy {h p : ι → ℝ} (hh : ∀ i, 0 < h i)
    (hs : ∑ i, p i = 1) : 1 ≤ (∑ i, (h i)⁻¹) * energy h p := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r := p) (f := fun i => (h i)⁻¹) (g := fun i => h i * (p i)^2) Finset.univ
    (fun i _ => (inv_pos.mpr (hh i)).le) (fun i _ => mul_nonneg (hh i).le (sq_nonneg _))
    (fun i _ => by rw [← mul_assoc, inv_mul_cancel₀ (hh i).ne', one_mul])
  simpa [hs, energy] using hc

private lemma energy_pos {h p : ι → ℝ} (hh : ∀ i, 0 < h i)
    (hs : ∑ i, p i = 1) : 0 < energy h p := by
  have hc := sum_one_energy hh hs
  have he := energy_nonneg h p fun i => (hh i).le
  by_contra! hle
  rw [le_antisymm hle he, mul_zero] at hc
  norm_num at hc

private lemma length_add_le (h p e : ι → ℝ) (hh : ∀ i, 0 ≤ h i) :
    Real.sqrt (energy h (fun i => p i + e i)) ≤
      Real.sqrt (energy h p) + Real.sqrt (energy h e) := by
  let c : ℝ := ∑ i, h i * p i * e i
  have hcs : c ^ 2 ≤ energy h p * energy h e := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun i _ => mul_nonneg (hh i) (sq_nonneg _)
    · exact fun i _ => mul_nonneg (hh i) (sq_nonneg _)
    · intro i _
      exact le_of_eq (by ring)
  have he₁ := energy_nonneg h p hh
  have he₂ := energy_nonneg h e hh
  have hc : c ≤ Real.sqrt (energy h p) * Real.sqrt (energy h e) := by
    rw [← Real.sqrt_mul he₁]
    exact Real.le_sqrt_of_sq_le hcs
  have hex : energy h (fun i => p i + e i) = energy h p + 2*c + energy h e := by
    unfold energy c
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [hex]
  nlinarith [Real.sq_sqrt he₁, Real.sq_sqrt he₂]

private lemma max_le_coeff_sq_energy [Nonempty ι] {h p : ι → ℝ}
    (hh : ∀ i, 0 < h i) (hs : ∑ i, p i = 1) :
    maxWeight h ≤ (errorCoefficient h : ℝ)^2 * energy h p := by
  have hmax (i : ι) : h i ≤ maxWeight h := Finset.le_sup' h (Finset.mem_univ i)
  have hm := (hh (Classical.arbitrary ι)).le.trans (hmax _)
  have hceil : Real.sqrt (maxWeight h * ∑ i, (h i)⁻¹) ≤ (errorCoefficient h : ℝ) :=
    Nat.le_ceil _
  have hc := (Real.sqrt_le_iff.mp hceil).2
  calc
    maxWeight h = maxWeight h * 1 := (mul_one _).symm
    _ ≤ maxWeight h * ((∑ i, (h i)⁻¹) * energy h p) :=
      mul_le_mul_of_nonneg_left (sum_one_energy hh hs) hm
    _ = (maxWeight h * ∑ i, (h i)⁻¹) * energy h p := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (energy_pos hh hs).le

/-- The comparison underlying the rational upper mesh bound. Both arrays are
ordinary coefficient probabilities. A one-sided comparison in every
coordinate suffices, including when some of the coordinates vanish. -/
theorem ratio_le_of_dominated [Nonempty ι] {h ℓ p q : ι → ℝ} {ρ : ℝ}
    (hh : ∀ i, 0 < h i) (hℓ : ∀ i, 0 ≤ ℓ i) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (ht : ∑ i, q i = 1)
    (hρ : 1 ≤ ρ) (hdom : ∀ i, p i ≤ ρ * q i) :
    ratio h ℓ p ≤ (1 + (errorCoefficient h : ℝ) * (ρ - 1))^2 * ratio h ℓ q := by
  classical
  let e := fun i => ρ * q i - p i
  let H : ℝ := errorCoefficient h
  let f : ℝ := 1 + H * (ρ - 1)
  have hH : 0 ≤ H := Nat.cast_nonneg _
  have hd : 0 ≤ ρ - 1 := sub_nonneg.mpr hρ
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have he (i) : 0 ≤ e i := sub_nonneg.mpr (hdom i)
  have hes : ∑ i, e i = ρ - 1 := by
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, ht, mul_one]
  have hmax (i : ι) : h i ≤ maxWeight h := Finset.le_sup' h (Finset.mem_univ i)
  have hm := (hh (Classical.arbitrary ι)).le.trans (hmax _)
  have hemax : energy h e ≤ maxWeight h * (ρ - 1)^2 := by
    calc
      energy h e ≤ ∑ i, maxWeight h * (e i)^2 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg _))
      _ = maxWeight h * ∑ i, (e i)^2 := (Finset.mul_sum ..).symm
      _ ≤ maxWeight h * (∑ i, e i)^2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => he i)) hm
      _ = _ := by rw [hes]
  have hep := energy_pos hh hs
  have heq := energy_pos hh ht
  have hen : Real.sqrt (energy h e) ≤ H * (ρ - 1) * Real.sqrt (energy h p) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc energy h e ≤ maxWeight h * (ρ - 1)^2 := hemax
         _ ≤ (H^2 * energy h p) * (ρ - 1)^2 :=
           mul_le_mul_of_nonneg_right (max_le_coeff_sq_energy hh hs) (sq_nonneg _)
         _ = _ := by simp only [mul_pow, Real.sq_sqrt hep.le]; ring
  have hl := length_add_le h p e (fun i => (hh i).le)
  have heid : energy h (fun i => p i + e i) = ρ^2 * energy h q := by
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [e]
    ring
  rw [heid] at hl
  have hg : Real.sqrt (ρ^2 * energy h q) ≤ f * Real.sqrt (energy h p) := by
    dsimp [f]
    linarith
  have hsq : ρ^2 * energy h q ≤ f^2 * energy h p := by
    have := (Real.sqrt_le_iff.mp hg).2
    simpa only [mul_pow, Real.sq_sqrt hep.le] using this
  have hlin : linearValue ℓ p ≤ ρ * linearValue ℓ q := by
    unfold linearValue
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hdom i) (hℓ i)
  have hln : 0 ≤ linearValue ℓ p := Finset.sum_nonneg fun i _ => mul_nonneg (hℓ i) (hp i)
  have hn : (linearValue ℓ p)^2 ≤ ρ^2 * (linearValue ℓ q)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hln hlin _
  have hfinish : (linearValue ℓ p)^2 * energy h q ≤
      (f^2 * (linearValue ℓ q)^2) * energy h p := by
    calc
      _ ≤ (ρ^2 * (linearValue ℓ q)^2) * energy h q :=
        mul_le_mul_of_nonneg_right hn heq.le
      _ = (linearValue ℓ q)^2 * (ρ^2 * energy h q) := by ring
      _ ≤ (linearValue ℓ q)^2 * (f^2 * energy h p) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = _ := by ring
  change (linearValue ℓ p)^2 / energy h p ≤ f^2 * ((linearValue ℓ q)^2 / energy h q)
  rw [← mul_div_assoc]
  exact (div_le_div_iff₀ hep heq).mpr hfinish

/-- Supremum of the quotient over a set of normalized coefficient vectors. -/
noncomputable def best (h ℓ : ι → ℝ) (S : Set (ι → ℝ)) : ℝ :=
  sSup (ratio h ℓ '' S)

theorem best_isGreatest {S : Set (ι → ℝ)} {h ℓ : ι → ℝ} (hK : IsCompact S)
    (hne : S.Nonempty) (hh : ∀ i, 0 < h i) (hs : ∀ p ∈ S, ∑ i, p i = 1) :
    IsGreatest (ratio h ℓ '' S) (best h ℓ S) := by
  have hc : ContinuousOn (ratio h ℓ) S := by
    unfold ratio
    apply ContinuousOn.div
    · exact (show Continuous (fun p => (linearValue ℓ p)^2) by unfold linearValue; fun_prop).continuousOn
    · exact (show Continuous (energy h) by unfold energy; fun_prop).continuousOn
    · exact fun p hp => (energy_pos hh (hs p hp)).ne'
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hne hc
  have hg : IsGreatest (ratio h ℓ '' S) (ratio h ℓ p) :=
    ⟨⟨p, hp, rfl⟩, fun _ ⟨y, hy, heq⟩ => heq ▸ hmax hy⟩
  rwa [best, hg.csSup_eq]

/-- Bracketing the actual two maxima using one-sided rounding into a finite
grid. All the extrema here are defined on the indicated arrays. -/
theorem best_bracket [Nonempty ι] {S G : Set (ι → ℝ)} {h ℓ : ι → ℝ} {ρ : ℝ}
    (hK : IsCompact S) (hne : S.Nonempty) (hG : G.Finite) (hsub : G ⊆ S)
    (hh : ∀ i, 0 < h i) (hℓ : ∀ i, 0 ≤ ℓ i)
    (hp : ∀ p ∈ S, ∀ i, 0 ≤ p i) (hs : ∀ p ∈ S, ∑ i, p i = 1) (hρ : 1 ≤ ρ)
    (hround : ∀ p ∈ S, ∃ q ∈ G, ∀ i, p i ≤ ρ * q i) :
    best h ℓ G ≤ best h ℓ S ∧
      best h ℓ S ≤ (1 + (errorCoefficient h : ℝ) * (ρ - 1))^2 * best h ℓ G := by
  have hC := best_isGreatest (ℓ := ℓ) hK hne hh hs
  obtain ⟨p, pS, hpC⟩ := hC.1
  obtain ⟨q, qG, hdom⟩ := hround p pS
  have hB := best_isGreatest (ℓ := ℓ) hG.isCompact ⟨q, qG⟩ hh (fun y hy => hs y (hsub hy))
  constructor
  · obtain ⟨b, bG, hb⟩ := hB.1
    exact hC.2 ⟨b, hsub bG, hb⟩
  · rw [← hpC]
    exact (ratio_le_of_dominated hh hℓ (hp p pS) (hs p pS) (hs q (hsub qG)) hρ hdom).trans
      (mul_le_mul_of_nonneg_left (hB.2 ⟨q, qG, rfl⟩) (sq_nonneg _))

/-- The factor tends to one and both ends of a multiplicative bracket converge
to the sharp value. No monotonicity of the grids is required. -/
theorem tendsto_of_bracket {B ρ : ℕ → ℝ} {C H : ℝ} (hH : 0 ≤ H)
    (hρ : ∀ m, 1 ≤ ρ m) (hlim : Tendsto ρ atTop (𝓝 1))
    (hbound : ∀ m, B m ≤ C ∧ C ≤ (1 + H * (ρ m - 1))^2 * B m) :
    Tendsto B atTop (𝓝 C) ∧ Tendsto (fun m => (1 + H * (ρ m - 1))^2 * B m) atTop (𝓝 C) := by
  let f := fun m => (1 + H * (ρ m - 1))^2
  have hf : Tendsto f atTop (𝓝 1) := by
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hl := (hc.add ((tendsto_const_nhds (x := H)).mul (hlim.sub hc))).pow 2
    simpa [f] using hl
  have hpos (m) : 0 < f m := by
    have hd := sub_nonneg.mpr (hρ m)
    dsimp [f]
    positivity
  have hC : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
  have hlo : Tendsto (fun m => C / f m) atTop (𝓝 C) := by
    change Tendsto ((fun _ : ℕ => C) / f) atTop (𝓝 C)
    simpa using hC.div hf one_ne_zero
  have hB := tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hC
    (fun m => (div_le_iff₀ (hpos m)).mpr (by simpa only [mul_comm] using (hbound m).2))
    (fun m => (hbound m).1)
  exact ⟨hB, by simpa [f] using hf.mul hB⟩

/-- Mesh $1/(m+1)$; the index starts at zero in order to avoid a zero denominator. -/
noncomputable def meshInflation (n d m : ℕ) : ℝ :=
  (1 + (2 * (d : ℝ) * (n : ℝ)) / ((m : ℝ) + 1))^d

theorem meshInflation_ge_one (n d m : ℕ) : 1 ≤ meshInflation n d m := by
  apply one_le_pow₀
  have : 0 ≤ (2 * (d : ℝ) * (n : ℝ)) / ((m : ℝ) + 1) := by positivity
  linarith

theorem tendsto_meshInflation (n d : ℕ) : Tendsto (meshInflation n d) atTop (𝓝 1) := by
  change Tendsto (fun m : ℕ => (1 + (2 * (d : ℝ) * (n : ℝ)) / ((m : ℝ) + 1))^d)
    atTop (𝓝 1)
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hl := (tendsto_const_div_atTop_nhds_zero_nat (2 * (d : ℝ) * (n : ℝ))).comp
    (tendsto_add_atTop_nat 1)
  simpa [meshInflation, Function.comp_def] using (hc.add hl).pow d

/-- The full grid convergence theorem, for any compact normalized locus and any
finite grids satisfying the coordinatewise outer-rounding estimate. -/
theorem tendsto_grid_bounds [Nonempty ι] {S : Set (ι → ℝ)} {G : ℕ → Set (ι → ℝ)}
    {h ℓ : ι → ℝ} (n d : ℕ) (hK : IsCompact S) (hne : S.Nonempty)
    (hG : ∀ m, (G m).Finite) (hsub : ∀ m, G m ⊆ S)
    (hh : ∀ i, 0 < h i) (hℓ : ∀ i, 0 ≤ ℓ i)
    (hp : ∀ p ∈ S, ∀ i, 0 ≤ p i) (hs : ∀ p ∈ S, ∑ i, p i = 1)
    (hround : ∀ m, ∀ p ∈ S, ∃ q ∈ G m, ∀ i, p i ≤ meshInflation n d m * q i) :
    Tendsto (fun m => best h ℓ (G m)) atTop (𝓝 (best h ℓ S)) ∧
    Tendsto (fun m => (1 + (errorCoefficient h : ℝ) * (meshInflation n d m - 1))^2 *
      best h ℓ (G m)) atTop (𝓝 (best h ℓ S)) := by
  apply tendsto_of_bracket (Nat.cast_nonneg _) (meshInflation_ge_one n d) (tendsto_meshInflation n d)
  intro m
  exact best_bracket hK hne (hG m) (hsub m) hh hℓ hp hs (meshInflation_ge_one n d m) (hround m)

end Diagonal.GridBounds
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/grid_bounds.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/grid_coordinates.lean -/
section


@[expose] public section

/-! # The multiplicities in the mesh comparison

Grid dominance controls ordinary coefficients. The numerator and diagonal energy
both transform exactly, including on faces where entries vanish.
-/

open Set DiagonalVolumePolynomials
open scoped BigOperators

noncomputable section

namespace Diagonal.Geometry

def fromOrdinary {n d : ℕ} (p : Coefficients n d) : Coefficients n d :=
  fun i => p i / (multiplicity i : ℝ)

theorem ordinary_fromOrdinary {n d : ℕ} (p : Coefficients n d) :
    ordinary (fromOrdinary p) = p := by
  funext i
  have hm : (multiplicity i : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos i).ne'
  unfold ordinary fromOrdinary
  field_simp

def meshWeight {n d : ℕ} (w : Coefficients n d) : Coefficients n d :=
  fun i => w i / (multiplicity i : ℝ)^2

def meshNumerator {n d : ℕ} (J : Finset (MultiIndex n d)) : Coefficients n d :=
  fun i => if i ∈ J then (multiplicity i : ℝ)⁻¹ else 0

theorem meshWeight_pos {n d : ℕ} {w : Coefficients n d} (hw : ∀ i, 0 < w i)
    (i : MultiIndex n d) : 0 < meshWeight w i := by
  have hm : (0 : ℝ) < multiplicity i := by exact_mod_cast multiplicity_pos i
  exact div_pos (hw i) (sq_pos_of_pos hm)

theorem meshNumerator_nonneg {n d : ℕ} (J : Finset (MultiIndex n d)) (i) :
    0 ≤ meshNumerator J i := by
  unfold meshNumerator
  split_ifs <;> positivity

theorem ratio_ordinary {n d : ℕ} (J : Finset (MultiIndex n d)) (w v : Coefficients n d) :
    GridBounds.ratio (meshWeight w) (meshNumerator J) (ordinary v) = ratio J w v := by
  classical
  have hnum : GridBounds.linearValue (meshNumerator J) (ordinary v) = ∑ i ∈ J, v i := by
    calc
      _ = ∑ i, if i ∈ J then v i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        have hm : (multiplicity i : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos i).ne'
        by_cases hi : i ∈ J <;> simp [meshNumerator, ordinary, hi, ← mul_assoc, hm]
      _ = _ := by simp
  have hen : Separation.energy (meshWeight w) (ordinary v) = Separation.energy w v := by
    apply Finset.sum_congr rfl
    intro i _
    have hm : (multiplicity i : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos i).ne'
    unfold meshWeight ordinary
    field_simp
  rw [GridBounds.ratio, hnum, hen, ratio]

theorem ordinaryRayRatio_smul {ι : Type*} [Fintype ι] (h ℓ p : ι → ℝ)
    {a : ℝ} (ha : a ≠ 0) : GridBounds.ratio h ℓ (a • p) = GridBounds.ratio h ℓ p := by
  have hlin : GridBounds.linearValue ℓ (a • p) = a * GridBounds.linearValue ℓ p := by
    unfold GridBounds.linearValue
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ℓ i * (a * p i) = _
    ring
  simp only [GridBounds.ratio, hlin, energy_smul, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 ha)

end Diagonal.Geometry
end -- closes the original EOF section from source line 17
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/grid_coordinates.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/monotonicity.lean -/
section


@[expose] public section

/-! # Coordinatewise monotonicity of every ordinary coefficient

The polynomial identity below sums over ordered words. Taking a coefficient
retains a finite sum of mixed volumes with the indicated multiplicities.
Thus pointwise inclusion of the bodies increases every coefficient separately.
-/

open Set DiagonalVolumePolynomials MeasureTheory MvPolynomial
open scoped BigOperators

noncomputable section

namespace Diagonal.Geometry

def wordExponent {n d : ℕ} (p : Fin d → Fin n) : Fin n →₀ ℕ :=
  ∑ j, Finsupp.single (p j) 1

theorem wordPolynomial_identity {n d : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} (hc : Realizes K c) :
    coefficientPolynomial c =
      ∑ p : Fin d → Fin n, MvPolynomial.monomial (wordExponent p)
        (mixedVolume volume (fun j => K (p j))) := by
  classical
  apply MvPolynomial.funext_set (fun _ => Set.Ici (0 : ℝ)) (fun _ => Set.Ici_infinite 0)
  intro t ht
  have ht' : ∀ i, 0 ≤ t i := fun i => ht i (Set.mem_univ _)
  have he := mixedVolume_weighted_sum_expansion volume (d := d) K t ht'
  rw [mixedVolume_diagonal volume (by simp [Space])] at he
  rw [← evaluate_eq_polynomial_eval, hc t ht']
  change volume.real (↑(∑ i, t i • K i) : Set (Space d)) = _
  rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [wordExponent, MvPolynomial.monomial_sum_index]
  change _ = MvPolynomial.eval t (C _ * ∏ j, X (p j))
  simp [mul_comm]

theorem ordinary_coefficients_mono {n d : ℕ} (hd : 0 < d) {K P : Fin n → Body d}
    {c e : Coefficients n d} (hc : Realizes K c) (he : Realizes P e)
    (hKP : ∀ i, K i ≤ P i) (α : MultiIndex n d) : c α ≤ e α := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [← coefficientPolynomial_coeff c α, ← coefficientPolynomial_coeff e α,
    wordPolynomial_identity hc, wordPolynomial_identity he]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  apply Finset.sum_le_sum
  intro p _
  split_ifs
  · exact mixedVolume_mono_all volume (by simp [Space]) _ _ (fun j => hKP (p j))
  · exact le_rfl

end Diagonal.Geometry
end -- closes the original EOF section from source line 17
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/monotonicity.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/normalize.lean -/
section


@[expose] public section

/-!
# A common affine position for outer lattice approximation

The maximal-volume simplex of the total Minkowski sum provides both the
bounding box for the individual summands and the inscribed coordinate cube
for their sum. Each original coefficient acquires the same positive factor.
-/

open Set MeasureTheory DiagonalVolumePolynomials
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
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/normalize.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/outer_grid.lean -/
section


@[expose] public section

/-!
# Outer approximation by a bounded lattice

Floor and ceiling in each coordinate place a point of the body in the convex
hull of lattice corners, including when some of the coordinates lie on the
boundary of the box. Taking the hull of all such nearby grid points gives the
simultaneous outer approximation.
-/

open Set
open scoped Pointwise BigOperators

namespace Diagonal.Geometry

/-- Executable rational grid, including all boundary vertices. -/
def rationalGridPoints (d m : ℕ) : Finset (Fin d → ℚ) :=
  Finset.univ.image (fun a : Fin d → Fin (2*m+1) => fun i => (a i : ℚ) / m)

/-- The finite list of admissible choices of a vertex set for one lattice polytope. -/
def rationalVertexChoices (d m : ℕ) : Finset (Finset (Fin d → ℚ)) :=
  (rationalGridPoints d m).powerset.erase ∅

theorem mem_rationalVertexChoices {d m : ℕ} (V : Finset (Fin d → ℚ)) :
    V ∈ rationalVertexChoices d m ↔ V.Nonempty ∧ V ⊆ rationalGridPoints d m := by
  simp [rationalVertexChoices, Finset.nonempty_iff_ne_empty]

noncomputable section

/-- All lattice vertices in the closed box `[0,2]^d` at mesh `1/m`. -/
def gridPoints (d m : ℕ) : Finset (Fin d → ℝ) := by
  classical
  exact Finset.univ.image (fun a : Fin d → Fin (2*m+1) => fun i => (a i : ℝ) / m)

/-- Real space and the rational enumeration have exactly the same grid vertices. -/
theorem mem_gridPoints_iff {d m : ℕ} (x : Fin d → ℝ) :
    x ∈ gridPoints d m ↔ ∃ q ∈ rationalGridPoints d m, (fun i => (q i : ℝ)) = x := by
  classical
  constructor
  · intro hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨fun i => (a i : ℚ) / m, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, ?_⟩
    funext i
    simp
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq
    refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
    funext i
    simp

/-- Every nonempty vertex set used by the outer rounding is the real image
of a nonempty member of the executable rational enumeration. -/
theorem exists_rational_vertex_choice {d m : ℕ} {V : Finset (Fin d → ℝ)}
    (hne : V.Nonempty) (hV : V ⊆ gridPoints d m) :
    ∃ U ∈ rationalVertexChoices d m, U.image (fun q i => (q i : ℝ)) = V := by
  classical
  let U := (rationalGridPoints d m).filter (fun q => (fun i => (q i : ℝ)) ∈ V)
  have heq : U.image (fun q i => (q i : ℝ)) = V := by
    ext x
    constructor
    · intro hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hq).2
    · intro hx
      obtain ⟨q, hq, hqx⟩ := (mem_gridPoints_iff x).mp (hV hx)
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqx ▸ hx⟩, hqx⟩
  have hU : U.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨q, hq, _⟩ := Finset.mem_image.mp (heq ▸ hx)
    exact ⟨q, hq⟩
  exact ⟨U, (mem_rationalVertexChoices U).mpr ⟨hU, Finset.filter_subset _ _⟩, heq⟩

/-- The closed box of sup-norm radius `1/m`. -/
def gridErrorBox (d m : ℕ) : Set (Fin d → ℝ) :=
  Icc (fun _ => -1 / (m : ℝ)) (fun _ => 1 / (m : ℝ))

private theorem exists_coordinate_bracket {m : ℕ} (hm : 0 < m) {x : ℝ}
    (hx : x ∈ Icc 0 2) :
    ∃ a b : Fin (2*m+1),
        (a : ℝ) / m ≤ x ∧ x ≤ (b : ℝ) / m ∧
        x - 1 / m ≤ (a : ℝ) / m ∧ (b : ℝ) / m ≤ x + 1 / m := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hnon : 0 ≤ x * m := mul_nonneg hx.1 hp.le
  have hbound : x * m ≤ (↑(2*m) : ℝ) := by
    exact_mod_cast (mul_le_mul_of_nonneg_right hx.2 hp.le)
  have hlo : ⌊x * m⌋₊ ≤ 2*m := Nat.floor_le_of_le hbound
  have hhi : ⌈x * m⌉₊ ≤ 2*m := Nat.ceil_le.mpr hbound
  refine ⟨⟨_, Nat.lt_succ_of_le hlo⟩, ⟨_, Nat.lt_succ_of_le hhi⟩, ?_⟩
  change (⌊x * m⌋₊ : ℝ) / m ≤ x ∧ x ≤ (⌈x * m⌉₊ : ℝ) / m ∧
    x - 1 / m ≤ (⌊x * m⌋₊ : ℝ) / m ∧ (⌈x * m⌉₊ : ℝ) / m ≤ x + 1 / m
  have hf := Nat.floor_le hnon
  have hc := Nat.le_ceil (x * m)
  have hcf : (⌈x * m⌉₊ : ℝ) ≤ (⌊x * m⌋₊ : ℝ) + 1 := by
    exact_mod_cast Nat.ceil_le_floor_add_one (x * m)
  constructor
  · exact (div_le_iff₀ hp).mpr hf
  constructor
  · exact (le_div_iff₀ hp).mpr hc
  constructor
  · apply (le_div_iff₀ hp).mpr
    rw [sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith [Nat.lt_floor_add_one (x * m)]
  · apply (div_le_iff₀ hp).mpr
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
    linarith

private theorem exists_grid_corners {d m : ℕ} (hm : 0 < m) {x : Fin d → ℝ}
    (hx : x ∈ Icc 0 2) :
    ∃ S : Set (Fin d → ℝ), x ∈ convexHull ℝ S ∧
      ∀ y ∈ S, y ∈ gridPoints d m ∧ y - x ∈ gridErrorBox d m := by
  classical
  choose a b hlo hhi hfarlo hfarhi using fun i : Fin d =>
    exists_coordinate_bracket hm (x := x i) ⟨hx.1 i, hx.2 i⟩
  let corners (i : Fin d) : Set ℝ := {(a i : ℝ) / m, (b i : ℝ) / m}
  refine ⟨Set.univ.pi corners, mem_convexHull_pi ?_, ?_⟩
  · intro i _
    change x i ∈ convexHull ℝ {(a i : ℝ) / m, (b i : ℝ) / m}
    rw [convexHull_pair, segment_eq_Icc ((hlo i).trans (hhi i))]
    exact ⟨hlo i, hhi i⟩
  · intro y hy
    have hc (i : Fin d) : y i = (a i : ℝ) / m ∨ y i = (b i : ℝ) / m := by
      exact hy i (Set.mem_univ _)
    have hgrid : y ∈ gridPoints d m := by
      let g : Fin d → Fin (2*m+1) := fun i => if y i = (a i : ℝ) / m then a i else b i
      apply Finset.mem_image.mpr
      refine ⟨g, Finset.mem_univ _, ?_⟩
      funext i
      dsimp [g]
      split_ifs with he
      · exact he.symm
      · exact ((hc i).resolve_left he).symm
    refine ⟨hgrid, ?_, ?_⟩
    · intro i
      change -1 / (m : ℝ) ≤ y i - x i
      rw [neg_div]
      rcases hc i with he | he <;> rw [he] <;> linarith [hfarlo i, hhi i, hfarhi i,
        (show 0 ≤ (1 : ℝ) / m by positivity)]
    · intro i
      change y i - x i ≤ 1 / (m : ℝ)
      rcases hc i with he | he <;> rw [he] <;> linarith [hfarlo i, hlo i, hfarhi i]

/-- Every convex body in the box has an outer finite grid hull, within one
mesh in every coordinate. -/
theorem exists_outer_grid_hull {d m : ℕ} (hm : 0 < m) (K : ConvexBody (Fin d → ℝ))
    (hK : (K : Set (Fin d → ℝ)) ⊆ Icc 0 2) :
    ∃ V : Finset (Fin d → ℝ), V.Nonempty ∧ V ⊆ gridPoints d m ∧
      (K : Set (Fin d → ℝ)) ⊆ convexHull ℝ (V : Set (Fin d → ℝ)) ∧
      convexHull ℝ (V : Set (Fin d → ℝ)) ⊆ (K : Set (Fin d → ℝ)) + gridErrorBox d m := by
  classical
  let V := (gridPoints d m).filter (fun y => ∃ x ∈ K, y - x ∈ gridErrorBox d m)
  have hinner : (K : Set (Fin d → ℝ)) ⊆ convexHull ℝ (V : Set (Fin d → ℝ)) := by
    intro x hx
    obtain ⟨S, hxS, hS⟩ := exists_grid_corners hm (hK hx)
    apply convexHull_mono ?_ hxS
    intro y hy
    exact Finset.mem_filter.mpr ⟨(hS y hy).1, x, hx, (hS y hy).2⟩
  refine ⟨V, Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp (K.nonempty.mono hinner)),
    Finset.filter_subset _ _, hinner, ?_⟩
  apply convexHull_min _ (K.convex.add (convex_Icc _ _))
  intro y hy
  obtain ⟨x, hx, he⟩ := (Finset.mem_filter.mp (show y ∈ V from hy)).2
  exact ⟨x, hx, y-x, he, add_sub_cancel _ _⟩

/-- A bundled polytope version of the same sandwich. -/
theorem exists_outer_grid_body {d m : ℕ} (hm : 0 < m) (K : ConvexBody (Fin d → ℝ))
    (hK : (K : Set (Fin d → ℝ)) ⊆ Icc 0 2) :
    ∃ (V : Finset (Fin d → ℝ)) (P : ConvexBody (Fin d → ℝ)), V.Nonempty ∧
      V ⊆ gridPoints d m ∧ (P : Set (Fin d → ℝ)) = convexHull ℝ (V : Set (Fin d → ℝ)) ∧
      K ≤ P ∧ (P : Set (Fin d → ℝ)) ⊆ (K : Set (Fin d → ℝ)) + gridErrorBox d m := by
  obtain ⟨V, hV, hgrid, hinner, houter⟩ := exists_outer_grid_hull hm K hK
  let P : ConvexBody (Fin d → ℝ) :=
    ⟨convexHull ℝ (V : Set (Fin d → ℝ)), convex_convexHull _ _,
      V.finite_toSet.isCompact_convexHull ℝ, (Finset.coe_nonempty.mpr hV).convexHull⟩
  exact ⟨V, P, hV, hgrid, rfl, hinner, houter⟩

/-- A common inner cube absorbs the sum of all rounding errors.  The translation
is determined by the center of the inner cube; the sharp dilation bound here
retains the mesh, dimension, and number of summands explicitly. -/
theorem outer_sum_dilation {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (L P : Fin n → Set (Fin d → ℝ)) (hconv : Convex ℝ (∑ i, L i))
    (hcube : ∃ a : Fin d → ℝ, ∀ x ∈ Icc (0 : Fin d → ℝ) (fun _ => (d : ℝ)⁻¹),
        a + x ∈ ∑ i, L i)
    (hP : ∀ i, P i ⊆ L i + gridErrorBox d m) :
    ∃ t : Fin d → ℝ, ∀ x ∈ ∑ i, P i,
      x - t ∈ (1 + 2 * (d : ℝ) * n / m) • (∑ i, L i) := by
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨a, ha⟩ := hcube
  let r := 2 * (d : ℝ) * n / m
  let b := (2 * (d : ℝ))⁻¹
  let c : Fin d → ℝ := a + fun _ => b
  have hr : 0 < r := by dsimp [r]; positivity
  have hrb : b * r = (n : ℝ) / m := by
    dsimp [r, b]
    field_simp
  have hbb : b + b = (d : ℝ)⁻¹ := by
    dsimp [b]
    field_simp
    ring
  refine ⟨-(r • c), ?_⟩
  intro x hx
  obtain ⟨p, hp, hsum⟩ := (Set.mem_fintype_sum P x).mp hx
  choose v hv e he hve using fun i => hP i (hp i)
  let E : Fin d → ℝ := ∑ i, e i
  have hxsplit : (∑ i, v i) + E = x := by
    rw [← hsum]
    dsimp [E]
    simpa only [← Finset.sum_add_distrib] using Finset.sum_congr rfl (fun i _ => hve i)
  have hecoord (j : Fin d) : -(n : ℝ) / m ≤ E j ∧ E j ≤ (n : ℝ) / m := by
    change -(n : ℝ) / m ≤ (∑ i, e i) j ∧ (∑ i, e i) j ≤ (n : ℝ) / m
    rw [Finset.sum_apply]
    have hlow := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => show -1 / (m : ℝ) ≤ e i j from (he i).1 j)
    have hhigh := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => show e i j ≤ 1 / (m : ℝ) from (he i).2 j)
    constructor
    · simpa [div_eq_mul_inv, mul_assoc] using hlow
    · simpa [div_eq_mul_inv, mul_assoc] using hhigh
  let u := c + r⁻¹ • E
  have hu : u ∈ ∑ i, L i := by
    have hu_eq : u = a + fun j => b + E j / r := by
      funext j
      simp only [u, c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [hu_eq]
    apply ha
    constructor
    · intro j
      change 0 ≤ b + E j / r
      have h := (le_div_iff₀ hr).2 (show -b * r ≤ E j by
        rw [neg_mul, hrb, ← neg_div]
        exact (hecoord j).1)
      linarith
    · intro j
      change b + E j / r ≤ (d : ℝ)⁻¹
      have h := (div_le_iff₀ hr).2 (show E j ≤ b * r by rw [hrb]; exact (hecoord j).2)
      linarith
  have hvs : ∑ i, v i ∈ ∑ i, L i := (Set.mem_fintype_sum L _).mpr ⟨v, hv, rfl⟩
  have hmem : (∑ i, v i) + r • u ∈ (1+r) • (∑ i, L i) := by
    rw [hconv.add_smul (by norm_num : (0 : ℝ) ≤ 1) hr.le, one_smul]
    exact ⟨_, hvs, _, ⟨u, hu, rfl⟩, rfl⟩
  have hru : r • u = r • c + E := by
    simp only [u, smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  change x - -(r • c) ∈ (1+r) • (∑ i, L i)
  convert hmem using 1
  rw [hru, ← hxsplit]
  abel

end

end Diagonal.Geometry
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/outer_grid.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/volume_bound.lean -/
section


@[expose] public section

/-! # The volume distortion of an outer lattice approximation -/

open Set DiagonalVolumePolynomials
open scoped BigOperators Pointwise

namespace Diagonal.Geometry

/-- Rounding all summands outwards increases their total volume by at most
this explicit factor, in coordinates containing the specified inner cube. -/
theorem outer_tuple_volume_le {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (L P : Fin n → Body d)
    (hcube : ∃ a : Space d, ∀ x ∈ Icc (0 : Space d) (fun _ => (d : ℝ)⁻¹),
      a + x ∈ ∑ i, L i)
    (hP : ∀ i, (P i : Set (Space d)) ⊆ (L i : Set (Space d)) + gridErrorBox d m) :
    bodyVolume (∑ i, P i) ≤ (1 + 2 * (d : ℝ) * n / m)^d * bodyVolume (∑ i, L i) := by
  let S := ∑ i, L i
  have hL : (S : Set (Space d)) = ∑ i, (L i : Set (Space d)) := coe_sum_body _ L
  have hcube' : ∃ a : Space d, ∀ x ∈ Icc (0 : Space d) (fun _ => (d : ℝ)⁻¹),
      a + x ∈ ∑ i, (L i : Set (Space d)) := by
    rw [← hL]
    exact hcube
  obtain ⟨t, h⟩ := outer_sum_dilation hn hd hm (fun i => (L i : Set (Space d)))
    (fun i => (P i : Set (Space d))) (hL ▸ S.convex) hcube' hP
  let s := 1 + 2 * (d : ℝ) * n / m
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hbound : (∑ i, P i) ≤ translateBody t (s • S) := by
    intro x hx
    apply (mem_translateBody _ _ _).mpr
    have hx' : x ∈ ∑ i, (P i : Set (Space d)) := by
      rw [← coe_sum_body]
      exact hx
    change x-t ∈ s • (S : Set (Space d))
    rw [hL]
    exact h x hx'
  exact (bodyVolume_mono hbound).trans_eq (by rw [bodyVolume_translate, bodyVolume_smul S hs])

end Diagonal.Geometry
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/volume_bound.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/domination.lean -/
section


@[expose] public section

/-! # A single outer grid tuple dominates every normalized ordinary coefficient -/

open Set DiagonalVolumePolynomials
open scoped BigOperators

noncomputable section

namespace Diagonal.Geometry

def IsGridTuple {n d : ℕ} (m : ℕ) (P : Fin n → Body d) : Prop :=
  ∀ i, ∃ V : Finset (Space d), V.Nonempty ∧ V ⊆ gridPoints d m ∧
    (P i : Set (Space d)) = convexHull ℝ (V : Set (Space d))

def meshRho (n d m : ℕ) : ℝ := (1 + Nat.cast (R := ℝ) 2 * (d : ℝ) * n / m)^d

theorem one_le_meshRho (n d m : ℕ) : 1 ≤ meshRho n d m := by
  apply one_le_pow₀
  exact le_add_of_nonneg_right (by positivity)

theorem exists_dominating_grid {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    {c : Coefficients n d} (hc : c ∈ VolumeLocus n d) (hc1 : ∑ α, c α = 1) :
    ∃ (P : Fin n → Body d) (e : Coefficients n d), IsGridTuple m P ∧
      Realizes P e ∧ 0 < ∑ α, e α ∧
      ∀ α, c α ≤ meshRho n d m * (e α / ∑ β, e β) := by
  classical
  obtain ⟨K, hK⟩ := hc
  have hvol : 0 < bodyVolume (∑ i, K i) := by rw [← hK.sum_coefficients, hc1]; norm_num
  obtain ⟨L, r, hr, hL, hbox, hcube⟩ := exists_lattice_normalization hd hK hvol
  choose V P hV using fun i => exists_outer_grid_body hm (L i) (hbox i)
  have hgrid : IsGridTuple m P := fun i =>
    ⟨V i, (hV i).1, (hV i).2.1, (hV i).2.2.1⟩
  have hLP : ∀ i, L i ≤ P i := fun i => (hV i).2.2.2.1
  obtain ⟨e, he⟩ := exists_volume_polynomial P
  have hlvol : bodyVolume (∑ i, L i) = r := by
    rw [← hL.sum_coefficients]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hc1, mul_one]
  have hsle : (∑ α, e α) ≤ meshRho n d m * r := by
    rw [he.sum_coefficients, ← hlvol]
    exact outer_tuple_volume_le hn hd hm L P hcube (fun i => (hV i).2.2.2.2)
  have hspos : 0 < ∑ α, e α := by
    rw [he.sum_coefficients]
    exact hr.trans_le (hlvol ▸ bodyVolume_mono (sum_body_mono hLP))
  refine ⟨P, e, hgrid, he, hspos, fun α => ?_⟩
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hspos).mpr
  calc
    c α * (∑ β, e β) ≤ c α * (meshRho n d m * r) :=
      mul_le_mul_of_nonneg_left hsle (hK.coefficients_nonnegative α)
    _ = meshRho n d m * (r * c α) := by ring
    _ ≤ meshRho n d m * e α :=
      mul_le_mul_of_nonneg_left (ordinary_coefficients_mono hd hL he hLP α)
        (zero_le_one.trans (one_le_meshRho n d m))

end Diagonal.Geometry
end -- closes the original EOF section from source line 15
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/domination.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/grid_section.lean -/
section


@[expose] public section

/-! # The finite geometric grid maxima and their explicit error bounds -/

open Set Filter DiagonalVolumePolynomials
open scoped BigOperators Topology

noncomputable section

namespace Diagonal.Geometry

/-- Ordinary monomial coefficients, normalized by the total Minkowski volume. -/
def ordinarySlice (n d : ℕ) : Set (Coefficients n d) :=
  {c | c ∈ VolumeLocus n d ∧ ∑ α, c α = 1}

/-- Normalized nonzero arrays of all tuples of grid polytopes at this mesh. -/
def ordinaryGridSlice (n d m : ℕ) : Set (Coefficients n d) :=
  {q | ∃ (P : Fin n → Body d) (e : Coefficients n d),
    IsGridTuple m P ∧ Realizes P e ∧ 0 < ∑ α, e α ∧ q = (∑ α, e α)⁻¹ • e}

theorem ordinaryGridSlice_subset (n d m : ℕ) (hd : 0 < d) :
    ordinaryGridSlice n d m ⊆ ordinarySlice n d := by
  rintro _ ⟨P, e, _, he, hpos, rfl⟩
  refine ⟨smul_mem_volumeLocus hd ⟨P, he⟩ (inv_nonneg.mpr hpos.le), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']

theorem isCompact_ordinarySlice (n d : ℕ) (hd : 0 < d) :
    IsCompact (ordinarySlice n d) := by
  apply IsCompact.of_isClosed_subset (s := Set.Icc (0 : Coefficients n d) 1) isCompact_Icc
  · exact (isClosed_volumeLocus n d hd).inter
      (isClosed_eq (continuous_coefficientSum n d) continuous_const)
  · intro c hc
    have hpos := volumeLocus_coefficients_nonnegative hc.1
    refine ⟨hpos, fun α => ?_⟩
    change c α ≤ 1
    rw [← hc.2]
    exact Finset.single_le_sum (f := c) (fun i _ => hpos i) (Finset.mem_univ _)

theorem ordinarySlice_nonempty (n d : ℕ) (hn : 0 < n) :
    (ordinarySlice n d).Nonempty := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let K : Fin n → Body d := fun j => if i = j then unitCube d else 0
  obtain ⟨c, hc⟩ := exists_volume_polynomial K
  refine ⟨c, ⟨K, hc⟩, ?_⟩
  rw [hc.sum_coefficients]
  simp [K]

/-- Every vertex-choice tuple determines its bodies by their hulls and their
coefficients by uniqueness of the realizing polynomial. -/
theorem finite_ordinaryGridSlice (n d m : ℕ) : (ordinaryGridSlice n d m).Finite := by
  classical
  let A := ↥(gridPoints d m).powerset
  let bodyOf (U : A) : Body d :=
    if h : U.val.Nonempty then
      ⟨convexHull ℝ (U.val : Set (Space d)), convex_convexHull _ _,
        U.val.finite_toSet.isCompact_convexHull ℝ, (Finset.coe_nonempty.mpr h).convexHull⟩
    else 0
  let coeff (U : Fin n → A) := Classical.epsilon (Realizes (fun i => bodyOf (U i)))
  let array (U : Fin n → A) : Coefficients n d := (∑ α, coeff U α)⁻¹ • coeff U
  apply (Set.finite_range array).subset
  rintro _ ⟨P, e, hg, he, _, rfl⟩
  choose V hV hsub hHull using hg
  let U : Fin n → A := fun i => ⟨V i, Finset.mem_powerset.mpr (hsub i)⟩
  have heq : (fun i => bodyOf (U i)) = P := by
    funext i
    apply ConvexBody.ext
    simpa [bodyOf, U, hV i] using (hHull i).symm
  have hreal : Realizes P (coeff U) := by
    change Realizes P (Classical.epsilon (Realizes (fun i => bodyOf (U i))))
    rw [heq]
    exact Classical.epsilon_spec ⟨e, he⟩
  have hec := hreal.unique he
  exact ⟨U, by simp only [array, hec]⟩

theorem ordinary_grid_round {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    {p : Coefficients n d} (hp : p ∈ ordinarySlice n d) :
    ∃ q ∈ ordinaryGridSlice n d m, ∀ i, p i ≤ meshRho n d m * q i := by
  obtain ⟨P,e,hg,he,hs,h⟩ := exists_dominating_grid hn hd hm hp.1 hp.2
  refine ⟨(∑ α, e α)⁻¹ • e, ⟨P,e,hg,he,hs,rfl⟩, ?_⟩
  intro i
  simpa only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using h i

theorem ordinary_grid_bracket {n d m : ℕ} [Nonempty (MultiIndex n d)]
    (hn : 0 < n) (hd : 0 < d) (hm : 0 < m) {h ℓ : Coefficients n d}
    (hh : ∀ i, 0 < h i) (hℓ : ∀ i, 0 ≤ ℓ i) :
    GridBounds.best h ℓ (ordinaryGridSlice n d m) ≤ GridBounds.best h ℓ (ordinarySlice n d) ∧
    GridBounds.best h ℓ (ordinarySlice n d) ≤
      (1 + (GridBounds.errorCoefficient h : ℝ) * (meshRho n d m - 1))^2 *
        GridBounds.best h ℓ (ordinaryGridSlice n d m) :=
  GridBounds.best_bracket (isCompact_ordinarySlice n d hd) (ordinarySlice_nonempty n d hn)
    (finite_ordinaryGridSlice n d m) (ordinaryGridSlice_subset n d m hd) hh hℓ
    (fun _ hp => volumeLocus_coefficients_nonnegative hp.1) (fun _ hp => hp.2)
    (one_le_meshRho n d m) (fun _ hp => ordinary_grid_round hn hd hm hp)

theorem ordinary_grid_limits {n d : ℕ} [Nonempty (MultiIndex n d)]
    (hn : 0 < n) (hd : 0 < d) {h ℓ : Coefficients n d}
    (hh : ∀ i, 0 < h i) (hℓ : ∀ i, 0 ≤ ℓ i) :
    Tendsto (fun m => GridBounds.best h ℓ (ordinaryGridSlice n d (m+1))) atTop
      (𝓝 (GridBounds.best h ℓ (ordinarySlice n d))) ∧
    Tendsto (fun m => (1 + (GridBounds.errorCoefficient h : ℝ) * (meshRho n d (m+1) - 1))^2 *
      GridBounds.best h ℓ (ordinaryGridSlice n d (m+1))) atTop
        (𝓝 (GridBounds.best h ℓ (ordinarySlice n d))) := by
  have hρ (m : ℕ) : meshRho n d (m+1) = GridBounds.meshInflation n d m := by
    simp [meshRho, GridBounds.meshInflation]
  apply GridBounds.tendsto_of_bracket (Nat.cast_nonneg _) (fun m => one_le_meshRho n d (m+1))
  · simpa only [hρ] using GridBounds.tendsto_meshInflation n d
  · intro m
    exact ordinary_grid_bracket hn hd (Nat.succ_pos m) hh hℓ

end Diagonal.Geometry
end -- closes the original EOF section from source line 13
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/grid_section.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/mesh.lean -/
section


@[expose] public section

/-! # The finite lattice error bound for the actual sharp constants

The grid comprises tuples of hulls of nonempty subsets of the lattice box.
Zero arrays are omitted on normalization. Both sides of the bracket converge
without nesting the grids.
-/

open Set Filter DiagonalVolumePolynomials
open scoped BigOperators Topology

noncomputable section

namespace Diagonal.Geometry

theorem positive_labels_index_nonempty (n d : ℕ) (hn : 0 < n) :
    Nonempty (MultiIndex n d) := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let f : Fin n → Fin (d+1) := fun j => if i = j then ⟨d, Nat.lt_succ_self _⟩ else 0
  refine ⟨⟨f, ?_⟩⟩
  have he (j) : (f j : ℕ) = if i = j then d else 0 := by
    by_cases h : i = j <;> simp [f, h]
  simp [he]

theorem sharpConstant_eq_ordinaryBest {n d : ℕ} (hd : 0 < d)
    (J : Finset (MultiIndex n d)) (w : Coefficients n d) :
    sharpConstant n d J w =
      GridBounds.best (meshWeight w) (meshNumerator J) (ordinarySlice n d) := by
  unfold sharpConstant GridBounds.best
  congr 1
  ext t
  constructor
  · rintro ⟨v, hv, rfl⟩
    let c := ordinary v
    have hc : c ∈ VolumeLocus n d := hv.1
    have hc0 : c ≠ 0 := by
      intro h
      apply ne_zero_of_sum_one (mixedSlice_sum hv)
      funext i
      have hh := congrFun h i
      change (multiplicity i : ℝ) * v i = 0 at hh
      exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast (multiplicity_pos i).ne')
    have hs := sum_pos_of_nonzero (volumeLocus_coefficients_nonnegative hc) hc0
    refine ⟨(∑ i, c i)⁻¹ • c, ⟨smul_mem_volumeLocus hd hc (inv_nonneg.mpr hs.le), ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
    · rw [ordinaryRayRatio_smul _ _ c (inv_ne_zero hs.ne')]
      exact ratio_ordinary J w v
  · rintro ⟨p, hp, rfl⟩
    let v := fromOrdinary p
    have hvp : ordinary v = p := ordinary_fromOrdinary p
    have hv : v ∈ mixedLocus n d := by
      change ordinary v ∈ VolumeLocus n d
      rw [hvp]
      exact hp.1
    have hv0 : v ≠ 0 := by
      intro h
      rw [h, ordinary_zero] at hvp
      exact ne_zero_of_sum_one hp.2 hvp.symm
    have hs := sum_pos_of_nonzero (mixedLocus_nonneg hv) hv0
    refine ⟨_, normalized_mem_mixedSlice hd hv hs, ?_⟩
    rw [ratio_smul J w v (inv_ne_zero hs.ne'), ← ratio_ordinary, hvp]

/-- Maximum on the ordinary normalized arrays of nonzero grid tuples, with the
numerator and denominator of the raw mixed-volume test. -/
def gridConstant (n d m : ℕ) (J : Finset (MultiIndex n d)) (w : Coefficients n d) : ℝ :=
  GridBounds.best (meshWeight w) (meshNumerator J) (ordinaryGridSlice n d m)

def upperGridConstant {n d : ℕ} (hn : 0 < n) (m : ℕ) (J : Finset (MultiIndex n d))
    (w : Coefficients n d) : ℝ :=
  letI := positive_labels_index_nonempty n d hn
  (1 + (GridBounds.errorCoefficient (meshWeight w) : ℝ) * (meshRho n d m - 1))^2 *
    gridConstant n d m J w

theorem geometric_grid_bracket {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (J : Finset (MultiIndex n d)) {w : Coefficients n d} (hw : ∀ i, 0 < w i) :
    gridConstant n d m J w ≤ sharpConstant n d J w ∧
      sharpConstant n d J w ≤ upperGridConstant hn m J w := by
  let _ := positive_labels_index_nonempty n d hn
  rw [sharpConstant_eq_ordinaryBest hd]
  exact ordinary_grid_bracket hn hd hm (meshWeight_pos hw) (meshNumerator_nonneg J)

theorem geometric_grid_limits {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (J : Finset (MultiIndex n d)) {w : Coefficients n d} (hw : ∀ i, 0 < w i) :
    Tendsto (fun m => gridConstant n d (m+1) J w) atTop (𝓝 (sharpConstant n d J w)) ∧
    Tendsto (fun m => upperGridConstant hn (m+1) J w) atTop (𝓝 (sharpConstant n d J w)) := by
  let _ := positive_labels_index_nonempty n d hn
  rw [sharpConstant_eq_ordinaryBest hd]
  simpa only [upperGridConstant, gridConstant, meshRho, GridBounds.meshInflation,
    Nat.cast_add, Nat.cast_one] using
    ordinary_grid_limits hn hd (meshWeight_pos hw) (meshNumerator_nonneg J)

/-- Every nonrealizable nonnegative array fails a positive-mesh upper test:
the finite-grid replacement of the sharp constant preserves completeness. -/
theorem realizes_iff_upper_grid_tests {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (v : Coefficients n d) :
    (∃ K : Fin n → Body d, Realizes K (ordinary v)) ↔ (∀ i, 0 ≤ v i) ∧
      ∀ (J : Finset (MultiIndex n d)) (w : MultiIndex n d → ℚ), (∀ i, 0 < w i) →
        ∀ m : ℕ, (∑ i ∈ J, v i)^2 ≤ upperGridConstant hn (m+1) J (fun i => (w i : ℝ)) *
          Separation.energy (fun i => (w i : ℝ)) v := by
  rw [realizes_iff_sharp_diagonals hn hd]
  constructor
  · rintro ⟨hp, ht⟩
    refine ⟨hp, fun J w hw m => ?_⟩
    have hw' (i) : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
    have he : 0 ≤ Separation.energy (fun i => (w i : ℝ)) v :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw' i).le (sq_nonneg _)
    exact (ht J w hw).trans (mul_le_mul_of_nonneg_right
      (geometric_grid_bracket hn hd (Nat.succ_pos m) J hw').2 he)
  · rintro ⟨hp, ht⟩
    refine ⟨hp, fun J w hw => ?_⟩
    have hw' (i) : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
    exact ge_of_tendsto' ((geometric_grid_limits hn hd J hw').2.mul_const _) (ht J w hw)

end Diagonal.Geometry
end -- closes the original EOF section from source line 18
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/mesh.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/endpoints.lean -/
section


@[expose] public section

/-! # The zero-dimensional and empty-tuple conventions -/

open Set DiagonalVolumePolynomials
open scoped BigOperators

namespace Diagonal.Geometry

def zeroIndex (n : ℕ) : MultiIndex n 0 := ⟨0, by simp⟩

theorem zeroIndex_unique {n : ℕ} (i : MultiIndex n 0) : i = zeroIndex n := by
  apply Subtype.ext
  funext j
  apply Fin.ext
  omega

theorem volume_zero_dim (K : Body 0) : bodyVolume K = 1 := by
  have he : K = unitCube 0 := by
    apply ConvexBody.ext
    ext x
    constructor
    · intro _
      obtain ⟨y, hy⟩ := (unitCube 0).nonempty
      exact Subsingleton.elim y x ▸ hy
    · intro _
      obtain ⟨y, hy⟩ := K.nonempty
      exact Subsingleton.elim y x ▸ hy
  rw [he, bodyVolume_unitCube]

theorem volumeLocus_zero_dim (n : ℕ) (c : Coefficients n 0) :
    c ∈ VolumeLocus n 0 ↔ c (zeroIndex n) = 1 := by
  let _ : Unique (MultiIndex n 0) := ⟨⟨zeroIndex n⟩, zeroIndex_unique⟩
  have hm (i : MultiIndex n 0) (j : Fin n) : (i.val j : ℕ) = 0 := by omega
  constructor
  · rintro ⟨K, hK⟩
    have hs := hK.sum_coefficients.trans (volume_zero_dim _)
    exact (Fintype.sum_unique _).symm.trans hs
  · intro hc
    refine ⟨fun _ => 0, fun t _ => ?_⟩
    unfold evaluate volumeFunction
    rw [volume_zero_dim]
    simpa [hm, Fintype.sum_unique, zeroIndex_unique (default : MultiIndex n 0)] using hc

theorem volumeLocus_no_labels {d : ℕ} (hd : 0 < d) (c : Coefficients 0 d) :
    c ∈ VolumeLocus 0 d ↔ c = 0 := by
  have hzero : c = 0 := by
    funext α
    have ha := α.2
    simp at ha
    omega
  exact ⟨fun _ => hzero, fun he => he ▸ zero_mem_volumeLocus hd⟩

end Diagonal.Geometry
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/endpoints.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/interval_tests.lean -/
section


@[expose] public section

/-! # Exact rational tests from coordinate enclosures on finite nets -/

open Set Filter
open scoped BigOperators Topology

namespace Diagonal.Geometry.IntervalTests

variable {ι : Type*} [Fintype ι]

def upper {k : Type*} [Field k] [LinearOrder k] (m : ι → k) (J : Finset ι)
    (q : ι → k) (δ : k) : k := (∑ i ∈ J, max (q i + δ) 0 / m i)^2

def lower {k : Type*} [Field k] [LinearOrder k] (m w q : ι → k) (δ : k) : k :=
  ∑ i, w i * (max (q i - δ) 0 / m i)^2

/-- Only net centers whose error boxes could meet the mass-one hyperplane need testing. -/
def Admitted (m : ι → ℚ) (J : Finset ι) (w : ι → ℚ) (a : ℚ)
    (net : Finset (ι → ℚ)) (δ : ℚ) : Prop :=
  ∀ q ∈ net, |(∑ i, q i) - 1| ≤ (Fintype.card ι : ℚ) * δ →
    upper m J q δ ≤ a * lower m w q δ

instance (m : ι → ℚ) (J : Finset ι) (w : ι → ℚ) (a : ℚ)
    (net : Finset (ι → ℚ)) (δ : ℚ) : Decidable (Admitted m J w a net δ) := by
  unfold Admitted
  infer_instance

abbrev cast (x : ι → ℚ) : ι → ℝ := fun i => (x i : ℝ)

omit [Fintype ι] in
private theorem cast_upper (m : ι → ℚ) (J : Finset ι) (q : ι → ℚ) (δ : ℚ) :
    ((upper m J q δ : ℚ) : ℝ) = upper (cast m) J (cast q) (δ : ℝ) := by
  simp [upper, cast, Rat.cast_max]

private theorem cast_lower (m w q : ι → ℚ) (δ : ℚ) :
    ((lower m w q δ : ℚ) : ℝ) = lower (cast m) (cast w) (cast q) (δ : ℝ) := by
  simp [lower, cast, Rat.cast_max]

theorem sound {m w : ι → ℚ} (hm : ∀ i, 0 < m i) (hw : ∀ i, 0 ≤ w i)
    {a : ℚ} (ha : 0 ≤ a) {net : Finset (ι → ℚ)} {δ : ℚ} {J : Finset ι}
    (h : Admitted m J w a net δ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) {q : ι → ℚ} (hq : q ∈ net)
    (hd : ∀ i, |(q i : ℝ) - x i| ≤ (δ : ℝ)) :
    (∑ i ∈ J, x i / (m i : ℝ))^2 ≤
      (a : ℝ) * Diagonal.Separation.energy (cast w) (fun i => x i / (m i : ℝ)) := by
  have hb : |(∑ i, (q i : ℝ)) - 1| ≤ (Fintype.card ι : ℝ) * δ := by
    rw [← hs, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |(q i : ℝ) - x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ι, (δ : ℝ) := Finset.sum_le_sum (fun i _ => hd i)
      _ = _ := by simp
  have hq' := h q hq (by exact_mod_cast hb)
  have hc : upper (cast m) J (cast q) (δ : ℝ) ≤
      (a : ℝ) * lower (cast m) (cast w) (cast q) (δ : ℝ) := by
    rw [← cast_upper, ← cast_lower, ← Rat.cast_mul]
    exact_mod_cast hq'
  have hm' (i) : (0 : ℝ) < m i := by exact_mod_cast hm i
  have hi (i) : x i ≤ max ((q i : ℝ) + δ) 0 := by
    exact (by linarith [(abs_le.mp (hd i)).1] : x i ≤ (q i : ℝ) + δ).trans (le_max_left _ _)
  have lo (i) : max ((q i : ℝ) - δ) 0 ≤ x i :=
    max_le (by linarith [(abs_le.mp (hd i)).2]) (hx i)
  apply le_trans _ (hc.trans _)
  · apply pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => div_nonneg (hx i) (hm' i).le)
    exact Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_right (hi i) (hm' i).le)
  · apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast ha)
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hw i)
    exact pow_le_pow_left₀ (div_nonneg (le_max_right _ _) (hm' i).le)
      (div_le_div_of_nonneg_right (lo i) (hm' i).le) 2

/-- Every strict bound on the mass-one part of a compact target has a finite rational
certificate. Each center is within the stated coordinate error of the target. -/
theorem exists_admitted {K : Set (ι → ℝ)} (hK : IsCompact K)
    (m w : ι → ℚ) (J : Finset ι) (a : ℚ)
    (net : ℕ → Finset (ι → ℚ)) (δ : ℕ → ℚ)
    (hδ : Tendsto (fun k => (δ k : ℝ)) atTop (𝓝 0))
    (near : ∀ k, ∀ q ∈ net k, ∃ y ∈ K, ∀ i, |(q i : ℝ) - y i| ≤ (δ k : ℝ))
    (strict : ∀ y ∈ K, (∑ i, y i) = 1 →
      upper (cast m) J y 0 < (a : ℝ) * lower (cast m) (cast w) y 0) :
    ∃ k, Admitted m J w a (net k) (δ k) := by
  classical
  by_contra! h
  have bad (k : ℕ) : ∃ q ∈ net k, |(∑ i, q i) - 1| ≤ (Fintype.card ι : ℚ) * δ k ∧
      a * lower m w q (δ k) < upper m J q (δ k) := by
    simpa [Admitted] using h k
  choose q hq hb he using bad
  choose y hy hd using fun k => near k (q k) (hq k)
  obtain ⟨z, hz, φ, hφ, hlim⟩ := hK.tendsto_subseq hy
  have heps : Tendsto (fun k => (δ (φ k) : ℝ)) atTop (𝓝 0) := hδ.comp hφ.tendsto_atTop
  have hqz : Tendsto (fun k => cast (q (φ k))) atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have H := (tendsto_pi_nhds.mp hlim i)
    have Herr : Tendsto (fun k => dist (y (φ k) i) (cast (q (φ k)) i)) atTop (𝓝 0) := by
      apply squeeze_zero (fun k => dist_nonneg) _ heps
      intro k
      simpa only [Real.dist_eq, abs_sub_comm (y (φ k) i), cast] using hd (φ k) i
    exact H.congr_dist Herr
  have ht := hqz.prodMk_nhds heps
  have hsum : Tendsto (fun k => ∑ i, cast (q (φ k)) i) atTop (𝓝 (∑ i, z i)) :=
    (show Continuous (fun x : ι → ℝ => ∑ i, x i) by fun_prop).continuousAt.tendsto.comp hqz
  have hzsum : (∑ i, z i) = 1 := by
    have Hb : |(∑ i, z i) - 1| ≤ (Fintype.card ι : ℝ) * 0 :=
      le_of_tendsto_of_tendsto' ((hsum.sub tendsto_const_nhds).abs) (heps.const_mul _) (fun k => by
        dsimp [cast]
        exact_mod_cast hb (φ k))
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using Hb))
  have HU : Continuous (fun t : (ι → ℝ) × ℝ => upper (cast m) J t.1 t.2) := by
    unfold upper
    fun_prop
  have HL : Continuous (fun t : (ι → ℝ) × ℝ => (a : ℝ) * lower (cast m) (cast w) t.1 t.2) := by
    unfold lower
    fun_prop
  apply (not_lt_of_ge _ (strict z hz hzsum))
  apply le_of_tendsto_of_tendsto' (HL.continuousAt.tendsto.comp ht) (HU.continuousAt.tendsto.comp ht)
  intro k
  change (a : ℝ) * lower (cast m) (cast w) (cast (q (φ k))) (δ (φ k) : ℝ) ≤
    upper (cast m) J (cast (q (φ k))) (δ (φ k) : ℝ)
  rw [← cast_upper, ← cast_lower, ← Rat.cast_mul]
  exact_mod_cast (he (φ k)).le

end Diagonal.Geometry.IntervalTests
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/interval_tests.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/rationality.lean -/
section


@[expose] public section

/-!
# An executable enumeration of rational diagonal inequalities

A certificate inspects only a finite list of rational coefficient approximants.
The upper and lower evaluations use the coordinate error enclosure from the
previously verified finite nets. Every rational bound strictly above the geometric
optimum receives a certificate by finitely many rational comparisons.
-/

open DiagonalVolumePolynomials Set Filter
open scoped BigOperators Topology

namespace Diagonal.Geometry.RationalTests

open Diagonal.Separation (energy)
open IntervalTests (Admitted upper lower)

abbrev Labels (n d : ℕ) := MultiIndex n d

def mRat {n d : ℕ} (i : Labels n d) : ℚ := multiplicity i

def admitted {n d : ℕ} (J : Finset (Labels n d)) (w : Labels n d → ℚ) (a : ℚ)
    (k : ℕ) : Prop :=
  Admitted mRat J w a (RationalCoefficientNets.coefficientNet n d d k)
    (RationalCoefficientNets.netError n d d k)

instance {n d : ℕ} (J : Finset (Labels n d)) (w : Labels n d → ℚ) (a : ℚ) (k : ℕ) :
    Decidable (admitted J w a k) := by
  unfold admitted
  infer_instance

private abbrev bounded (n d : ℕ) : Set (Coefficients n d) :=
  boundedVolumeLocus n d (Icc (fun _ => -(d : ℝ)) (fun _ => (d : ℝ)))

private theorem covers {n d : ℕ} (k : ℕ) {x : Coefficients n d} (hx : x ∈ bounded n d) :
    ∃ q ∈ RationalCoefficientNets.coefficientNet n d d k,
      ∀ i, |(q i : ℝ) - x i| ≤ (RationalCoefficientNets.netError n d d k : ℝ) := by
  obtain ⟨q, hq, hdist⟩ := RationalCoefficientNets.coefficientNet_covers n d d k
    (WithLp.toLp 2 x) ⟨x, hx, rfl⟩
  refine ⟨q, hq, fun i => ?_⟩
  have H := (PiLp.dist_apply_le (WithLp.toLp 2 x) (QuadraticSeparation.ofRat q) i).trans hdist
  change dist (x i) (q i : ℝ) ≤ _ at H
  simpa only [Real.dist_eq, abs_sub_comm (q i : ℝ)] using H

private theorem near {n d : ℕ} (k : ℕ) (q : Labels n d → ℚ)
    (hq : q ∈ RationalCoefficientNets.coefficientNet n d d k) :
    ∃ y ∈ bounded n d,
      ∀ i, |(q i : ℝ) - y i| ≤ (RationalCoefficientNets.netError n d d k : ℝ) := by
  obtain ⟨_, ⟨y, hy, rfl⟩, hdist⟩ := RationalCoefficientNets.coefficientNet_near n d d k q hq
  refine ⟨y, hy, fun i => ?_⟩
  exact (PiLp.dist_apply_le (QuadraticSeparation.ofRat q) (WithLp.toLp 2 y) i).trans hdist

private theorem rawOrd {n d : ℕ} (i : Labels n d) (a : ℝ) (v : Coefficients n d) :
    (a • ordinary v) i / (mRat i : ℝ) = (a • v) i := by
  have hp : (multiplicity i : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos i).ne'
  simp only [mRat, ordinary, Pi.smul_apply, smul_eq_mul, Rat.cast_natCast]
  field_simp [hp]

/-- Every admitted test holds for every tuple of actual convex bodies. -/
theorem valid {n d : ℕ} (hd : 0 < d) {v : Coefficients n d} (hv : v ∈ mixedLocus n d)
    {J : Finset (Labels n d)} {w : Labels n d → ℚ} (hw : ∀ i, 0 < w i)
    {a : ℚ} (ha : 0 ≤ a) {k : ℕ} (h : admitted J w a k) :
    (∑ i ∈ J, v i)^2 ≤ (a : ℝ) * energy (IntervalTests.cast w) v := by
  by_cases hv0 : v = 0
  · simp [hv0, energy]
  let c := ordinary v
  have hc : c ∈ VolumeLocus n d := hv
  have hc0 : c ≠ 0 := by
    intro hz
    apply hv0
    funext i
    have H := congrFun hz i
    change (multiplicity i : ℝ) * v i = 0 at H
    exact (mul_eq_zero.mp H).resolve_left (by exact_mod_cast (multiplicity_pos i).ne')
  let s := ∑ i, c i
  have hs : 0 < s := sum_pos_of_nonzero (volumeLocus_coefficients_nonnegative hc) hc0
  let x := s⁻¹ • c
  have hx : x ∈ bounded n d := normalized_mem_explicit_boundedLocus hd hc hs
  have hxs : ∑ i, x i = 1 := by
    simp only [x, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  obtain ⟨q, hq, hδ⟩ := covers k hx
  have H := IntervalTests.sound (m := @mRat n d) (w := w)
    (fun i => by unfold mRat; exact_mod_cast multiplicity_pos i) (fun i => (hw i).le) ha h
    (x := x) (fun i => mul_nonneg (inv_nonneg.mpr hs.le) (volumeLocus_coefficients_nonnegative hc i))
    hxs hq hδ
  have he (i) : x i / (mRat i : ℝ) = (s⁻¹ • v) i := rawOrd i s⁻¹ v
  rw [show (fun i => x i / (mRat i : ℝ)) = s⁻¹ • v from funext he, energy_smul] at H
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_pow] at H
  apply le_of_mul_le_mul_left (a := (s⁻¹)^2) _ (sq_pos_of_pos (inv_pos.mpr hs))
  simpa only [mul_assoc, mul_left_comm (↑a : ℝ)] using H

/-- Every rational constant strictly larger than the sharp constant has a finite certificate. -/
theorem exists_certificate {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (J : Finset (Labels n d))
    (w : Labels n d → ℚ) (hw : ∀ i, 0 < w i) (a : ℚ)
    (ha : sharpConstant n d J (IntervalTests.cast w) < (a : ℝ)) :
    ∃ k, admitted J w a k := by
  apply IntervalTests.exists_admitted (K := bounded n d)
    (isCompact_boundedVolumeLocus n d isCompact_Icc) mRat w J a
    (RationalCoefficientNets.coefficientNet n d d) (RationalCoefficientNets.netError n d d)
    (RationalCoefficientNets.model n d d).error_tendsto near
  intro y hy hsum
  have hyV := boundedVolumeLocus_subset n d _ hy
  have hyn := volumeLocus_coefficients_nonnegative hyV
  let v : Coefficients n d := fun i => y i / (mRat i : ℝ)
  have he : ordinary v = y := by
    funext i
    have hp : (multiplicity i : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos i).ne'
    simp only [ordinary, v, mRat, Rat.cast_natCast]
    field_simp [hp]
  have hv : v ∈ mixedLocus n d := by
    change ordinary v ∈ VolumeLocus n d
    rwa [he]
  have hv0 : v ≠ 0 := by
    intro hz
    have hyz : y = 0 := by simpa [hz, ordinary] using he.symm
    exact ne_zero_of_sum_one hsum hyz
  have hw' (i) : 0 < IntervalTests.cast w i := by exact_mod_cast hw i
  have Hp := energy_pos hw' hv0
  have H := (sharp_inequality hn hd hv J hw').trans_lt (mul_lt_mul_of_pos_right ha Hp)
  simpa only [upper, lower, add_zero, sub_zero, max_eq_left (hyn _),
    IntervalTests.cast, energy, v] using H

/-- A natural-number code returns a rational test precisely when its finite rational
certificate passes. The net evaluation and all comparisons are executable. -/
abbrev Descriptor (n d : ℕ) := Finset (Labels n d) × (Labels n d → ℚ) × ℚ × ℕ

def enumerate (n d : ℕ) (k : ℕ) : Option (Descriptor n d) :=
  match Encodable.decode (α := Descriptor n d) k with
  | none => none
  | some (J, w, a, l) =>
    if (∀ i, 0 < w i) ∧ 0 ≤ a ∧ admitted J w a l then some (J, w, a, l) else none

theorem enumerate_encode {n d : ℕ} (J : Finset (Labels n d)) (w : Labels n d → ℚ)
    (a : ℚ) (k : ℕ) (hw : ∀ i, 0 < w i) (ha : 0 ≤ a) (hc : admitted J w a k) :
    enumerate n d (Encodable.encode ((J, w, a, k) : Descriptor n d)) = some (J, w, a, k) := by
  simp [enumerate, Encodable.encodek, hw, ha, hc]

/-- A coefficient-only enumerable family of rational diagonal quadratic inequalities,
including arbitrary repeated coefficients and every boundary stratum. -/
theorem realizes_iff_enumerated {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (v : Coefficients n d) :
    (∃ K : Fin n → Body d, Realizes K (ordinary v)) ↔ (∀ i, 0 ≤ v i) ∧
      ∀ (k : ℕ) (J : Finset (Labels n d)) (w : Labels n d → ℚ) (a : ℚ) (l : ℕ),
      enumerate n d k = some (J, w, a, l) →
        (∑ i ∈ J, v i)^2 ≤ (a : ℝ) * energy (IntervalTests.cast w) v := by
  change v ∈ mixedLocus n d ↔ _
  constructor
  · intro hv
    refine ⟨mixedLocus_nonneg hv, ?_⟩
    intro k J w a l hk
    unfold enumerate at hk
    split at hk
    · contradiction
    · split at hk
      · obtain ⟨hw, ha, hcert⟩ := ‹(∀ _, _) ∧ _ ∧ _›
        cases hk
        exact valid hd hv hw ha hcert
      · contradiction
  · rintro ⟨hpos, hall⟩
    apply (mixedLocus_iff_full_sharp hn hd v).mpr ⟨hpos, ?_⟩
    intro w hw
    by_cases hz : v = 0
    · simp [hz, energy]
    let W := IntervalTests.cast w
    have hw' (i) : 0 < W i := by dsimp [W, IntervalTests.cast]; exact_mod_cast hw i
    have hE := energy_pos hw' hz
    by_contra! hfail
    have hgap : sharpConstant n d Finset.univ W <
        (∑ i, v i)^2 / energy W v := (lt_div_iff₀ hE).mpr hfail
    obtain ⟨a, ha, ha'⟩ := exists_rat_btwn hgap
    obtain ⟨l, hl⟩ := exists_certificate hn hd Finset.univ w hw a ha
    obtain ⟨z, _, hval, _⟩ := sharpConstant_attained n d hn hd Finset.univ hw'
    have hC : 0 ≤ sharpConstant n d Finset.univ W := by
      rw [hval]
      exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => mul_nonneg (hw' i).le (sq_nonneg _))
    have ha0 : 0 ≤ a := by exact_mod_cast (hC.trans ha.le)
    have H := hall _ Finset.univ w a l (enumerate_encode _ _ _ _ hw ha0 hl)
    exact (not_le_of_gt ((lt_div_iff₀ hE).mp ha')) H

end Diagonal.Geometry.RationalTests
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/rationality.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/polynomials.lean -/
section


@[expose] public section

/-! # The polynomial formulation, with literal evaluation at all nonnegative weights -/

open DiagonalVolumePolynomials
open scoped BigOperators

noncomputable section

namespace Diagonal.Geometry

def IsVolumePolynomial {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ K : Fin n → Body d, ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) →
    MvPolynomial.eval t p = bodyVolume (weightedSum K t)

def mixedEntries {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) : Coefficients n d :=
  fromOrdinary (coefficientsOfPolynomial p)

theorem isVolumePolynomial_iff_realizes {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous d) :
    IsVolumePolynomial (d := d) p ↔ ∃ K : Fin n → Body d, Realizes K (ordinary (mixedEntries d p)) := by
  rw [mixedEntries, ordinary_fromOrdinary]
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨K, realizes_of_homogeneous_polynomial K p hp hK⟩
  · rintro ⟨K, hK⟩
    refine ⟨K, fun t ht => ?_⟩
    simpa only [evaluate_eq_polynomial_eval, coefficientPolynomial_coefficientsOfPolynomial p hp,
      volumeFunction] using hK t ht

theorem polynomial_iff_sharp {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous d) :
    IsVolumePolynomial (d := d) p ↔
      (∀ α, 0 ≤ mixedEntries d p α) ∧
      ∀ (J : Finset (MultiIndex n d)) (w : MultiIndex n d → ℚ), (∀ i, 0 < w i) →
        (∑ i ∈ J, mixedEntries d p i)^2 ≤ sharpConstant n d J (fun i => (w i : ℝ)) *
          Separation.energy (fun i => (w i : ℝ)) (mixedEntries d p) :=
  (isVolumePolynomial_iff_realizes p hp).trans (realizes_iff_sharp_diagonals hn hd _)

theorem polynomial_iff_enumerated {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous d) :
    IsVolumePolynomial (d := d) p ↔ (∀ i, 0 ≤ mixedEntries d p i) ∧
      ∀ (k : ℕ) (J : Finset (MultiIndex n d)) (w : MultiIndex n d → ℚ) (a : ℚ) (l : ℕ),
        RationalTests.enumerate n d k = some (J,w,a,l) →
        (∑ i ∈ J, mixedEntries d p i)^2 ≤ (a : ℝ) *
          Separation.energy (fun i => (w i : ℝ)) (mixedEntries d p) :=
  (isVolumePolynomial_iff_realizes p hp).trans (RationalTests.realizes_iff_enumerated hn hd _)

theorem polynomial_zero_dim {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsVolumePolynomial (d := 0) p ↔ p = 1 := by
  constructor
  · rintro ⟨K,hK⟩
    apply MvPolynomial.funext_set (fun _ => Set.Ici (0 : ℝ)) (fun _ => Set.Ici_infinite 0)
    intro t ht
    rw [hK t (fun i => ht i (Set.mem_univ _)), volume_zero_dim]
    simp
  · rintro rfl
    refine ⟨fun _ => 0, fun t _ => ?_⟩
    simp [volume_zero_dim]

theorem polynomial_no_labels {d : ℕ} (hd : 0 < d) (p : MvPolynomial (Fin 0) ℝ)
    (hp : p.IsHomogeneous d) : IsVolumePolynomial (d := d) p ↔ p = 0 := by
  rw [isVolumePolynomial_iff_realizes p hp, mixedEntries, ordinary_fromOrdinary]
  change coefficientsOfPolynomial p ∈ VolumeLocus 0 d ↔ p = 0
  rw [volumeLocus_no_labels hd]
  constructor
  · intro h
    rw [← coefficientPolynomial_coefficientsOfPolynomial p hp, h]
    simp [coefficientPolynomial]
  · rintro rfl
    ext i
    simp [coefficientsOfPolynomial]

/-- Complete recognition in arbitrary degree and number of variables. In positive
degree with at least one label, every displayed test is an enumerable rational
quadratic inequality involving only the coefficients of the proposed polynomial. -/
theorem polynomial_iff {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous d) :
    IsVolumePolynomial (d := d) p ↔
      if d = 0 then p = 1 else if n = 0 then p = 0 else
        (∀ i, 0 ≤ mixedEntries d p i) ∧
        ∀ (k : ℕ) (J : Finset (MultiIndex n d)) (w : MultiIndex n d → ℚ) (a : ℚ) (l : ℕ),
          RationalTests.enumerate n d k = some (J,w,a,l) →
          (∑ i ∈ J, mixedEntries d p i)^2 ≤ (a : ℝ) *
            Separation.energy (fun i => (w i : ℝ)) (mixedEntries d p) := by
  by_cases hd : d = 0
  · subst d
    simpa only [ite_true] using polynomial_zero_dim p
  · rw [ite_eq_right hd]
    by_cases hn : n = 0
    · subst n
      simpa only [ite_true] using polynomial_no_labels (Nat.pos_of_ne_zero hd) p hp
    · rw [ite_eq_right hn]
      exact polynomial_iff_enumerated (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hd) p hp

end Diagonal.Geometry
end -- closes the original EOF section from source line 14
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/polynomials.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/finite_precision.lean -/
section


@[expose] public section

/-! # Finite precision on the simplex of mixed entries -/

open Set Filter DiagonalVolumePolynomials
open scoped BigOperators Topology

noncomputable section

namespace Diagonal.Geometry.FinitePrecision

variable {ι : Type*} [Fintype ι]

/-- Positive integer counts of total `k + card ι`. Their normalized vectors
are exactly the positive rational probability vectors at this denominator. -/
abbrev Counts (ι : Type*) [Fintype ι] (k : ℕ) :=
  {a : ι → Fin (k + Fintype.card ι + 1) //
    (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) = k + Fintype.card ι}

def centerRat {k : ℕ} (a : Counts ι k) (i : ι) : ℚ :=
  (a.val i : ℚ) / (k + Fintype.card ι)

def center {k : ℕ} (a : Counts ι k) (i : ι) : ℝ := (centerRat a i : ℝ)

theorem center_eq {k : ℕ} (a : Counts ι k) (i : ι) :
    center a i = (a.val i : ℝ) / (k + Fintype.card ι) := by
  simp [center, centerRat]

theorem center_pos {k : ℕ} (hk : 0 < k) (a : Counts ι k) (i : ι) :
    0 < center a i := by
  rw [center_eq]
  have hi : (0 : ℝ) < (a.val i : ℕ) := by exact_mod_cast a.property.1 i
  positivity

theorem center_sum {k : ℕ} (hk : 0 < k) (a : Counts ι k) :
    ∑ i, center a i = 1 := by
  have he : (∑ i, (a.val i : ℝ)) = (k : ℝ) + Fintype.card ι := by
    exact_mod_cast a.property.2
  simp only [center_eq, ← Finset.sum_div, he, div_self (by positivity : (k : ℝ) + Fintype.card ι ≠ 0)]

/-- Round each coordinate down, add one, and put the remaining integer
mass on any one coordinate. The guarantee is one-sided even at zero. -/
theorem exists_counts [Nonempty ι] {k : ℕ} (hk : 0 < k) (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1) :
    ∃ a : Counts ι k, ∀ i, (k : ℝ) * u i ≤
      ((k : ℝ) + Fintype.card ι) * center a i := by
  classical
  let N := Fintype.card ι
  let f (i : ι) := ⌊(k : ℝ) * u i⌋₊
  let b (i : ι) := f i + 1
  have hfR : (∑ i, (f i : ℝ)) ≤ k := by
    calc _ ≤ ∑ i, (k : ℝ) * u i :=
           Finset.sum_le_sum (fun i _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hu i)))
         _ = _ := by rw [← Finset.mul_sum, hs, mul_one]
  have hf : ∑ i, f i ≤ k := by exact_mod_cast hfR
  have hb : ∑ i, b i ≤ k + N := by
    simpa [b, Finset.sum_add_distrib, N] using Nat.add_le_add_right hf N
  let j := Classical.arbitrary ι
  let c (i : ι) := b i + if j = i then k+N-∑ s, b s else 0
  have hc : ∑ i, c i = k+N := by
    simp [c, Finset.sum_add_distrib, Nat.add_sub_of_le hb]
  have hcb (i) : b i ≤ c i := Nat.le_add_right _ _
  have hD (i) : c i ≤ k+N := by
    rw [← hc]
    exact Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  let a : Counts ι k := ⟨fun i => ⟨c i, Nat.lt_succ_of_le (hD i)⟩,
    fun i => (Nat.succ_pos (f i)).trans_le (hcb i), hc⟩
  refine ⟨a, fun i => ?_⟩
  rw [center_eq, mul_div_cancel₀ _ (by positivity : (k : ℝ) + Fintype.card ι ≠ 0)]
  have hi := (Nat.lt_floor_add_one ((k : ℝ) * u i)).le
  have hbc : (b i : ℝ) ≤ (c i : ℝ) := by exact_mod_cast hcb i
  exact (by simpa [b, f] using hi : (k : ℝ) * u i ≤ b i).trans hbc

def quadratic (r x : ι → ℝ) : ℝ := ∑ i, (x i)^2 / r i

def distance (x y : ι → ℝ) : ℝ := ∑ i, |x i - y i|

private theorem rounded_energy {k : ℕ} (hk : 0 < k) {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1) (a : Counts ι k)
    (ha : ∀ i, (k : ℝ)*u i ≤ ((k : ℝ)+Fintype.card ι) * center a i) :
    quadratic (center a) u ≤ 1 + (Fintype.card ι : ℝ)/k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let t := ((k : ℝ) + Fintype.card ι)/k
  have ht (i) : u i ≤ t * center a i := by
    dsimp [t]
    rw [div_mul_eq_mul_div, le_div_iff₀ hk', mul_comm (u i)]
    exact ha i
  calc quadratic (center a) u ≤ ∑ i, t * u i := by
         apply Finset.sum_le_sum
         intro i _
         apply (div_le_iff₀ (center_pos hk a i)).2
         nlinarith [mul_le_mul_of_nonneg_right (ht i) (hu i)]
       _ = t := by rw [← Finset.mul_sum, hs, mul_one]
       _ = _ := by dsimp [t]; field_simp

private theorem distance_le_sqrt {r z : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hrs : ∑ i, r i = 1) (hzs : ∑ i, z i = 1) {δ : ℝ}
    (he : quadratic r z ≤ 1 + δ) : distance z r ≤ Real.sqrt δ := by
  have hchi : (∑ i, (z i-r i)^2/r i) = quadratic r z - 1 := by
    calc _ = ∑ i, ((z i)^2/r i - 2*z i + r i) := by
           apply Finset.sum_congr rfl
           intro i _
           field_simp [(hr i).ne']
           ring
         _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                          ← Finset.mul_sum, hzs, hrs]; unfold quadratic; ring
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r := fun i => |z i - r i|) (f := r) (g := fun i => (z i-r i)^2/r i) Finset.univ
    (fun i _ => (hr i).le) (fun i _ => div_nonneg (sq_nonneg _) (hr i).le)
    (fun i _ => by rw [sq_abs, mul_div_cancel₀ _ (hr i).ne'])
  apply Real.le_sqrt_of_sq_le
  change (∑ i, |z i-r i|)^2 ≤ δ
  rw [hrs, one_mul, hchi] at hcs
  linarith

private theorem triangle (x r z : ι → ℝ) : distance x z ≤ distance x r + distance z r := by
  unfold distance
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (abs_sub_le (x i) (r i) (z i)).trans_eq
    (by rw [abs_sub_comm (r i) (z i)])

/-- Finite sharp tests imply proximity to a point of the tested locus. -/
theorem sharp_precision [Nonempty ι] {k : ℕ} (hk : 0 < k) {S : Set (ι → ℝ)}
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1)
    (hsS : ∀ z ∈ S, ∑ i, z i = 1)
    (hpass : ∀ a : Counts ι k, ∃ z ∈ S, quadratic (center a) z ≤ quadratic (center a) u) :
    ∃ z ∈ S, distance u z ≤ 2 * Real.sqrt ((Fintype.card ι : ℝ)/k) := by
  obtain ⟨a, ha⟩ := exists_counts hk u hu hs
  obtain ⟨z, hz, he⟩ := hpass a
  have heU := rounded_energy hk hu hs a ha
  have dU := distance_le_sqrt (center_pos hk a) (center_sum hk a) hs heU
  have dZ := distance_le_sqrt (center_pos hk a) (center_sum hk a) (hsS z hz) (he.trans heU)
  exact ⟨z, hz, (triangle u (center a) z).trans (by linarith)⟩

/-- Finite mesh tests allowing the indicated multiplicative slack produce the
stated proximity bound with a point of the finite grid itself. -/
theorem mesh_precision [Nonempty ι] {k : ℕ} (hk : 0 < k) (hkN : Fintype.card ι ≤ k)
    {G : Set (ι → ℝ)} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1)
    (hsG : ∀ z ∈ G, ∑ i, z i = 1)
    (hpass : ∀ a : Counts ι k, ∃ z ∈ G, quadratic (center a) z ≤
      (1 + (Fintype.card ι : ℝ) / k) * quadratic (center a) u) :
    ∃ z ∈ G, distance u z ≤ (1 + Real.sqrt 3) * Real.sqrt ((Fintype.card ι : ℝ)/k) := by
  let δ := (Fintype.card ι : ℝ)/k
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hδ1 : δ ≤ 1 := (div_le_one hk').mpr (by exact_mod_cast hkN)
  obtain ⟨a, ha⟩ := exists_counts hk u hu hs
  obtain ⟨z, hz, he⟩ := hpass a
  have heU := rounded_energy hk hu hs a ha
  have heZ : quadratic (center a) z ≤ 1 + 3*δ := by
    calc quadratic (center a) z ≤ (1+δ) * (1+δ) :=
           he.trans (mul_le_mul_of_nonneg_left heU (by positivity))
         _ ≤ _ := by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ1)]
  have dU := distance_le_sqrt (center_pos hk a) (center_sum hk a) hs heU
  have dZ := distance_le_sqrt (center_pos hk a) (center_sum hk a) (hsG z hz) heZ
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)] at dZ
  change distance u (center a) ≤ Real.sqrt δ at dU
  refine ⟨z, hz, (triangle u (center a) z).trans ?_⟩
  change _ ≤ (1 + Real.sqrt 3) * Real.sqrt δ
  linarith

/-- Actual positive rational weights entering each finite family. -/
def weights {k : ℕ} (a : Counts ι k) (i : ι) : ℚ := (centerRat a i)⁻¹

def realWeights {k : ℕ} (a : Counts ι k) (i : ι) : ℝ := (weights a i : ℝ)

theorem realWeights_pos {k : ℕ} (hk : 0 < k) (a : Counts ι k) (i : ι) :
    0 < realWeights a i := by
  simpa [realWeights, weights, center] using inv_pos.mpr (center_pos hk a i)

theorem quadratic_eq_energy {k : ℕ} (a : Counts ι k) (z : ι → ℝ) :
    quadratic (center a) z = Separation.energy (realWeights a) z := by
  simp [quadratic, Separation.energy, center, realWeights, weights, div_eq_inv_mul]

/-- Passing just the finite set of full-numerator sharp inequalities forces
the asserted distance to a normalized array of actual mixed volumes. -/
theorem geometric_sharp_precision {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hk : 0 < k)
    {u : Coefficients n d} (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1)
    (htest : ∀ a : Counts (MultiIndex n d) k,
      1 ≤ sharpConstant n d Finset.univ (realWeights a) * Separation.energy (realWeights a) u) :
    ∃ z ∈ mixedSlice n d, distance u z ≤ 2 * Real.sqrt ((Fintype.card (MultiIndex n d) : ℝ)/k) := by
  let _ := positive_labels_index_nonempty n d hn
  apply sharp_precision hk hu hs (fun _ hz => mixedSlice_sum hz)
  intro a
  obtain ⟨z, hz, hval, _⟩ := sharpConstant_attained n d hn hd Finset.univ (realWeights_pos hk a)
  have he := htest a
  rw [hval, ratio, mixedSlice_sum hz, one_pow, one_div_mul_eq_div] at he
  refine ⟨z, hz, ?_⟩
  rw [quadratic_eq_energy, quadratic_eq_energy]
  exact (one_le_div (energy_pos (realWeights_pos hk a) (ne_zero_of_sum_one (mixedSlice_sum hz)))).mp he

/-- Grid arrays in *raw* coordinates (renormalized to sum to one), retaining the
link to a tuple of hulls of vertices from the specified grid. -/
def rawGridSlice (n d m : ℕ) : Set (Coefficients n d) :=
  {z | ∃ p ∈ ordinaryGridSlice n d m,
    z = (∑ i, fromOrdinary p i)⁻¹ • fromOrdinary p}

private theorem normalize_grid {n d m : ℕ} (hd : 0 < d) {p : Coefficients n d}
    (hp : p ∈ ordinaryGridSlice n d m) :
    0 < ∑ i, fromOrdinary p i := by
  have hp' := ordinaryGridSlice_subset n d m hd hp
  have hv : fromOrdinary p ∈ mixedLocus n d := by
    change ordinary (fromOrdinary p) ∈ VolumeLocus n d
    rw [ordinary_fromOrdinary]
    exact hp'.1
  apply sum_pos_of_nonzero (mixedLocus_nonneg hv)
  intro hz
  have h := ordinary_fromOrdinary p
  rw [hz, ordinary_zero] at h
  exact ne_zero_of_sum_one hp'.2 h.symm

theorem rawGridSlice_sum {n d m : ℕ} (hd : 0 < d) {z : Coefficients n d}
    (hz : z ∈ rawGridSlice n d m) : ∑ i, z i = 1 := by
  obtain ⟨p,hp,rfl⟩ := hz
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    inv_mul_cancel₀ (normalize_grid hd hp).ne']

private theorem grid_attains_raw {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (w : Coefficients n d) (hw : ∀ i, 0 < w i) :
    ∃ z ∈ rawGridSlice n d m, gridConstant n d m Finset.univ w = ratio Finset.univ w z := by
  obtain ⟨p, hp⟩ := ordinarySlice_nonempty n d hn
  obtain ⟨q, hq, _⟩ := ordinary_grid_round hn hd hm hp
  obtain ⟨x, hx, hmax⟩ := (GridBounds.best_isGreatest (ℓ := meshNumerator Finset.univ)
    (finite_ordinaryGridSlice n d m).isCompact ⟨q, hq⟩ (meshWeight_pos hw)
    (fun _ hy => (ordinaryGridSlice_subset n d m hd hy).2)).1
  refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
  rw [ratio_smul _ _ _ (inv_ne_zero (normalize_grid hd hx).ne')]
  rw [← ratio_ordinary, ordinary_fromOrdinary]
  exact hmax.symm

theorem geometric_mesh_precision {n d m k : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hm : 0 < m) (hk : 0 < k) (hkN : Fintype.card (MultiIndex n d) ≤ k)
    {u : Coefficients n d} (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1)
    (hmesh : ∀ a : Counts (MultiIndex n d) k,
      upperGridConstant hn m Finset.univ (realWeights a) ≤ (1+(Fintype.card (MultiIndex n d) : ℝ)/k) *
        gridConstant n d m Finset.univ (realWeights a))
    (htest : ∀ a : Counts (MultiIndex n d) k,
      1 ≤ upperGridConstant hn m Finset.univ (realWeights a) * Separation.energy (realWeights a) u) :
    ∃ z ∈ rawGridSlice n d m, distance u z ≤
      (1+Real.sqrt 3) * Real.sqrt ((Fintype.card (MultiIndex n d) : ℝ)/k) := by
  let _ := positive_labels_index_nonempty n d hn
  apply mesh_precision hk hkN hu hs (fun _ hz => rawGridSlice_sum hd hz)
  intro a
  obtain ⟨z, hz, hval⟩ := grid_attains_raw hn hd hm (realWeights a) (realWeights_pos hk a)
  let δ := (Fintype.card (MultiIndex n d) : ℝ)/k
  have hEU := energy_pos (realWeights_pos hk a) (ne_zero_of_sum_one hs)
  have hEZ := energy_pos (realWeights_pos hk a) (ne_zero_of_sum_one (rawGridSlice_sum hd hz))
  have h1 := (htest a).trans (mul_le_mul_of_nonneg_right (hmesh a) hEU.le)
  rw [hval, ratio, rawGridSlice_sum hd hz, one_pow] at h1
  have h2 : (1:ℝ) ≤ ((1+δ) * Separation.energy (realWeights a) u)/Separation.energy (realWeights a) z := by
    convert h1 using 1
    dsimp [δ]
    ring
  exact ⟨z, hz, by simpa only [quadratic_eq_energy] using (one_le_div hEZ).mp h2⟩

/-- A single mesh eventually satisfies the requisite relative precision for
every positive denominator count vector, by finiteness of the count grid. -/
theorem eventually_precision_mesh {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, ∀ a : Counts (MultiIndex n d) k,
      upperGridConstant hn (m+1) Finset.univ (realWeights a) ≤
        (1 + (Fintype.card (MultiIndex n d) : ℝ)/k) * gridConstant n d (m+1) Finset.univ (realWeights a) := by
  classical
  let _ := positive_labels_index_nonempty n d hn
  let δ := (Fintype.card (MultiIndex n d) : ℝ)/k
  have hδ : 0 < δ := by dsimp [δ]; positivity
  apply Filter.eventually_all.mpr
  intro a
  let H : ℝ := GridBounds.errorCoefficient (meshWeight (realWeights a))
  have hρ : Tendsto (fun m => meshRho n d (m+1)) atTop (𝓝 1) := by
    have heq : (fun m => meshRho n d (m+1)) = GridBounds.meshInflation n d := by
      funext m
      simp [meshRho, GridBounds.meshInflation]
    rw [heq]
    exact GridBounds.tendsto_meshInflation n d
  have hlim : Tendsto (fun m => (1 + H*(meshRho n d (m+1)-1))^2) atTop (𝓝 1) := by
    have Hlim : Tendsto (fun _ : ℕ => H) atTop (𝓝 H) := tendsto_const_nhds
    have oneLim : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using (oneLim.add (Hlim.mul (hρ.sub oneLim))).pow 2
  filter_upwards [hlim.eventually_lt_const (show 1 < 1+δ by linarith)] with m hfac
  obtain ⟨z,hz,hval⟩ := grid_attains_raw hn hd (Nat.succ_pos m) (realWeights a) (realWeights_pos hk a)
  have hpos : 0 ≤ gridConstant n d (m+1) Finset.univ (realWeights a) := by
    rw [hval, ratio]
    exact div_nonneg (sq_nonneg _) (energy_pos (realWeights_pos hk a) (ne_zero_of_sum_one (rawGridSlice_sum hd hz))).le
  exact mul_le_mul_of_nonneg_right hfac.le hpos

end Diagonal.Geometry.FinitePrecision
end -- closes the original EOF section from source line 13
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/finite_precision.lean -/
