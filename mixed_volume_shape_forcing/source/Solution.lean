module

public import mixed_volume_shape_forcing

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Metric Polynomial
open scoped BigOperators Pointwise Topology

namespace VolumePolynomials.PalomarGeometry
universe uPG
/-- The exact normalized interval, with explicit natural casts. -/
abbrev SegmentChoice := ℕ → Icc (- ((Nat.cast 1 : ℝ) / Nat.cast 2)) ((Nat.cast 1 : ℝ) / Nat.cast 2)
/-- The actual infinite sum of the selected segment coefficients. -/
noncomputable def seriesPoint {E : Type uPG} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℕ → E) (t : SegmentChoice) : E :=
  ∑' n, (t n : ℝ) • u n
/-- The literal range of all segment choices. -/
def segmentSeries {E : Type uPG} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℕ → E) : Set E := Set.range (seriesPoint u)
/-- The exact angle arccos(1/3), with explicit natural casts. -/
def angle : ℝ := Real.arccos ((Nat.cast 1 : ℝ) / Nat.cast 3)
/-- A whole exposed face which is a nondegenerate closed segment. -/
def IsExposedEdge {E : Type uPG} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K F : Set E) : Prop :=
  ∃ l : E →L[ℝ] ℝ, l ≠ 0 ∧ F = l.toExposed K ∧
    ∃ a v : E, v ≠ 0 ∧
      F = {x | ∃ t : Icc (- ((Nat.cast 1 : ℝ) / Nat.cast 2)) ((Nat.cast 1 : ℝ) / Nat.cast 2),
        x = a + (t : ℝ) • v}
end VolumePolynomials.PalomarGeometry

namespace VolumePolynomials
/-- The literal carrier of the source forced body. -/
def PalomarForcedSet (lam : ℝ) : Set (ℝ × ℝ) :=
  PalomarGeometry.segmentSeries (Holonomy.weightedOrbit lam)
end VolumePolynomials
namespace VolumePolynomials
/-- Equality of the explicit normalized half with the original literal. -/
theorem palomarHalf_eq : ((Nat.cast 1 : ℝ) / Nat.cast 2) = (1/2 : ℝ) := by norm_num
/-- Equality of the explicit normalized third with the original literal. -/
theorem palomarThird_eq : ((Nat.cast 1 : ℝ) / Nat.cast 3) = (1/3 : ℝ) := by norm_num
/-- Exact equality of the original and normalized coefficient types. -/
theorem palomarSegmentChoice_oldFormula :
    PalomarGeometry.SegmentChoice = (ℕ → Icc (- (1/2 : ℝ)) (1/2 : ℝ)) :=
  congrArg (fun h : ℝ => (ℕ → Icc (-h) h)) palomarHalf_eq
/-- The literal normalized series has exactly the displayed sum. -/
theorem palomarSeriesPoint_oldFormula {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℕ → E) (t : PalomarGeometry.SegmentChoice) :
    PalomarGeometry.seriesPoint u t = ∑' n, (t n : ℝ) • u n := by rfl
/-- Coefficient-wise identity transports the entire series range in both directions. -/
theorem palomarSegmentSeries_eq_source {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℕ → E) :
    PalomarGeometry.segmentSeries u = segmentSeries u := by
  ext x
  change (∃ t : PalomarGeometry.SegmentChoice, PalomarGeometry.seriesPoint u t = x) ↔
    (∃ t : SegmentChoice, seriesPoint u t = x)
  constructor
  · rintro ⟨t, ht⟩
    let s : SegmentChoice := fun n => ⟨(t n : ℝ), by simpa only [palomarHalf_eq] using (t n).property⟩
    refine ⟨s, ?_⟩
    have hs : seriesPoint u s = PalomarGeometry.seriesPoint u t := by rfl
    exact hs.trans ht
  · rintro ⟨s, hs⟩
    let t : PalomarGeometry.SegmentChoice := fun n =>
      ⟨(s n : ℝ), by simpa only [palomarHalf_eq] using (s n).property⟩
    refine ⟨t, ?_⟩
    have ht : PalomarGeometry.seriesPoint u t = seriesPoint u s := by rfl
    exact ht.trans hs
/-- The canonical Nat eliminator retains precisely the original coefficient formula. -/
theorem palomarRationalSineCoefficient_oldFormula (n : ℕ) :
    rationalSineCoefficient n =
      (match n with
       | 0 => 0
       | k + 1 => |(Polynomial.Chebyshev.U ℚ (k : ℤ)).eval (1 / 3)|) := by
  cases n <;> rfl
/-- Exact angle equality supplies every analytic clause in the shape theorem. -/
theorem palomarAngle_oldFormula : PalomarGeometry.angle = Real.arccos (1/3) :=
  congrArg Real.arccos palomarThird_eq
theorem palomarAngle_eq_source : PalomarGeometry.angle = Holonomy.angle :=
  palomarAngle_oldFormula
/-- The complete exposed-face predicate is transported without dropping a clause. -/
theorem palomarIsExposedEdge_eq_source {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (K F : Set E) :
    PalomarGeometry.IsExposedEdge K F ↔ Holonomy.IsExposedEdge K F := by
  unfold PalomarGeometry.IsExposedEdge Holonomy.IsExposedEdge
  rw [palomarHalf_eq]
namespace ShapeConditions
/-- The distinguished label retains its original Fin numeral. -/
theorem palomarBodyA_oldFormula : bodyA = (6 : Label) := by rfl
/-- The complete parameter and coefficient substitution is unchanged. -/
theorem palomarAssignment_oldFormula (lam a : ℝ) (c : Coefficients 9 3) :
    assignment lam a c = Sum.elim (fun i : Fin 2 => if i = 0 then lam else a) c := by rfl
end ShapeConditions
end VolumePolynomials


open VolumePolynomials VolumePolynomials.Main VolumePolynomials.ShapeConditions
open VolumePolynomials.Holonomy
namespace PalomarVolumePolynomials
private def areaWeight (s : ℝ) : Label → ℝ := unitWeight bodyA + Pi.single e₃ s

private theorem slice_affine (K : Label → Body 3) (hk : IsCalibratedTuple K)
    (s : ℝ) (hs : 0 ≤ s) :
    volumeFunction K (areaWeight s) = bodyVolume (K bodyA) +
      s * volume.real (PlanarExtrusion.projection
        ((projectionFrame 2 0) '' (K bodyA : Set ThreeSpace))) := by
  classical
  have hn (i : Label) : 0 ≤ (Pi.single e₃ s : Label → ℝ) i := by
    simp [Pi.single_apply]; split <;> simp_all
  have hv : projectionFrame 2 0 (axis 2) = (1,0) := by
    simp [projectionFrame_apply, axis, Pi.single_apply, Fin.succAbove_ne, Fin.ne_succAbove]
  have hv' : projectionFrame 2 0 (s • axis 2) = (s,0) := by simp [hv]
  have hg := ProductExtrusion.realVolume_add_centered_segment_nonneg (projectionFrame 2 0)
    (projectionFrame_measurePreserving 2 0) (K bodyA).isCompact (K bodyA).convex hv' hs
  rw [areaWeight, volumeFunction, weightedSum_add K _ _ (unitWeight_nonneg _) hn,
    weightedSum_single, weightedSum_unitWeight, show K e₃ = centeredBody (axis 2) from hk.segments 2]
  change volume.real ((K bodyA : Set ThreeSpace) + s • (centeredBody (axis 2) : Set ThreeSpace)) = _
  rw [centeredBody_carrier, show ∀ (X : Set ThreeSpace), s • X = (fun x => s • x) '' X from fun _ => rfl, Set.image_image]
  simp only [Function.comp_apply, bodyVolume]
  convert hg using 2 <;> first | rfl | (congr 2; funext t; exact smul_comm s t (axis 2))

private theorem slice_coefficient (c : Coefficients 9 3) (β : MultiIndex 9 3)
    (hβ : ∀ i, (β.val i : ℕ) = if i = bodyA then 2 else if i = e₃ then 1 else 0) :
    18 * evaluate c (areaWeight 1) - 9 * evaluate c (areaWeight 2) +
      2 * evaluate c (areaWeight 3) - 11 * evaluate c (areaWeight 0) = 6*c β := by
  classical
  have ne : bodyA ≠ e₃ := by decide
  have wA (s : ℝ) : areaWeight s bodyA = 1 := by simp [areaWeight,unitWeight,Pi.single_apply, ne, Ne.symm ne]
  have wE (s : ℝ) : areaWeight s e₃ = s := by simp [areaWeight,unitWeight,Pi.single_apply, ne, Ne.symm ne]
  let mon (α : MultiIndex 9 3) (s : ℝ) := ∏ i, areaWeight s i ^ (α.val i : ℕ)
  have coeff (α : MultiIndex 9 3) :
      18*mon α 1 - 9*mon α 2 + 2*mon α 3 - 11*mon α 0 = if α = β then 6 else 0 := by
    by_cases supp : ∀ i, i ≠ bodyA → i ≠ e₃ → (α.val i : ℕ) = 0
    · have reduce (s : ℝ) : mon α s = s ^ (α.val e₃ : ℕ) := by
        have he := Finset.prod_subset (Finset.subset_univ ({bodyA,e₃} : Finset Label))
          (f := fun i => areaWeight s i ^ (α.val i : ℕ))
          (by intro i _ h; simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h; simp [supp i h.1 h.2])
        simpa [mon,ne,wA,wE] using he.symm
      have total := α.property
      have he := Finset.sum_subset (Finset.subset_univ ({bodyA,e₃} : Finset Label))
        (f := fun i => (α.val i : ℕ))
        (by intro i _ h; simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h; exact supp i h.1 h.2)
      have deg : (α.val bodyA : ℕ) + (α.val e₃ : ℕ) = 3 := by simpa [ne] using he.trans total
      have eq : α = β ↔ (α.val e₃ : ℕ) = 1 := by
        constructor
        · rintro rfl; simp [hβ,Ne.symm ne]
        · intro h
          apply Subtype.ext; funext i; apply Fin.ext; rw [hβ]
          split_ifs with hA hE
          · subst i; omega
          · subst i; exact h
          · exact supp i hA hE
      simp only [reduce,eq]
      generalize hx : (α.val e₃ : ℕ) = k at *
      have bound : k ≤ 3 := by omega
      interval_cases k <;> norm_num
    · push Not at supp
      obtain ⟨i,hA,hE,hi⟩ := supp
      have zero (s : ℝ) : mon α s = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [areaWeight,unitWeight, Pi.single_apply, hA,hE,Ne.symm hA,Ne.symm hE, hi]
      have hn : α ≠ β := by rintro rfl; exact hi (by simp [hβ,hA,hE])
      simp [zero,hn]
  unfold evaluate
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ α, c α * (if α = β then 6 else 0) := by
      apply Finset.sum_congr rfl
      intro α _
      rw [← coeff]
      dsimp [mon]
      ring
    _ = _ := by simp [mul_ite,mul_comm]

theorem shape_forcing :
    ∃ P Q : List RationalPolynomial,
      P.length = 39 ∧ Q.length = 8 ∧
      (∀ lam : ℝ, 0 < lam → lam < 1 →
        volume.real (PalomarForcedSet lam) = realAreaSeries VolumePolynomials.PalomarGeometry.angle lam) ∧
      (∀ (lam a : ℝ) (c : Coefficients 9 3), c ∈ VolumeLocus 9 3 →
        SatisfiesShapeSystem P Q lam a c → ∀ β : MultiIndex 9 3,
        (∀ i, (β.val i : ℕ) = if i = bodyA then 2 else if i = (2 : Fin 9) then 1 else 0) →
        volume.real (PalomarForcedSet lam) = c β) ∧
      (∀ lam a : ℝ,
        (∃ c ∈ VolumeLocus 9 3, SatisfiesShapeSystem P Q lam a c) ↔
          0 < lam ∧ lam < 1 ∧ a = realAreaSeries VolumePolynomials.PalomarGeometry.angle lam) ∧
      (∀ (lam a : ℝ) (c : Coefficients 9 3) (K : Fin 9 → Body 3),
        Realizes K c → SatisfiesShapeSystem P Q lam a c →
          ∃ (hlam₀ : 0 < lam) (hlam₁ : lam < 1),
            AffineCopy (PalomarForcedSet lam) (K bodyA) ∧
            Set.Infinite {R : Set ThreeSpace | VolumePolynomials.PalomarGeometry.IsExposedEdge (K bodyA) R} ∧
            ¬ TauCeti.IsSemialgebraic (K bodyA : Set ThreeSpace)) ∧
      (∀ (lam : ℝ) (hlam₀ : 0 < lam) (hlam₁ : lam < 1),
        Set.Infinite {F : Set Plane | VolumePolynomials.PalomarGeometry.IsExposedEdge (PalomarForcedSet lam) F} ∧
        ¬ TauCeti.IsSemialgebraic ((Homeomorph.finTwoArrow (X := ℝ)) ⁻¹'
          (PalomarForcedSet lam : Set Plane))) ∧
      (∀ lam : ℝ, (realAreaSeries VolumePolynomials.PalomarGeometry.angle lam : ℂ) = areaGeneratingFunction VolumePolynomials.PalomarGeometry.angle (lam : ℂ)) ∧
      AnalyticOnNhd ℂ (areaGeneratingFunction VolumePolynomials.PalomarGeometry.angle) (ball 0 1) ∧
      (∀ ζ : Circle, ¬ HasLocalContinuousExtension (areaGeneratingFunction VolumePolynomials.PalomarGeometry.angle) ζ) ∧
      (∀ n : ℕ, iteratedDeriv n (areaGeneratingFunction VolumePolynomials.PalomarGeometry.angle) 0 / (n.factorial : ℂ) =
        (areaTaylorCoefficient n : ℂ)) ∧
      (∀ p : Polynomial (Polynomial ℝ), p ≠ 0 →
        ¬ ∀ lam : ℝ, lam ∈ Ioo 0 1 →
          p.eval₂ (Polynomial.evalRingHom lam) (realAreaSeries VolumePolynomials.PalomarGeometry.angle lam) = 0) ∧
      (letI : Algebra (RatFunc ℝ) PositiveRealGerm := rationalFunctionGermAlgebra
       Transcendental (RatFunc ℝ)
         (Filter.Germ.ofFun (realAreaSeries VolumePolynomials.PalomarGeometry.angle) : PositiveRealGerm)) := by
  have af (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam < 1) :
      volume.real (PalomarForcedSet lam) = realAreaSeries VolumePolynomials.PalomarGeometry.angle lam := by
    simpa only [forcedBody_carrier, PalomarForcedSet, palomarSegmentSeries_eq_source,
      palomarAngle_eq_source] using forcedBody_area lam h₀.le h₁
  refine ⟨equations, inequalities, equations_length, inequalities_length, af, ?_, ?_⟩
  · intro lam a c hmem cond β hβ
    obtain ⟨K,hK⟩ := hmem
    change Holds lam a c at cond
    have hv := cond.ordinary_volume hK
    obtain ⟨L,hKL,hL⟩ := normalize_shape_conditions lam a K hv
    obtain ⟨h₀,h₁,ha⟩ := (feasible_iff_area_graph lam a).mp ⟨c,⟨K,hK⟩,cond⟩
    have ev (s : ℝ) (hs : 0 ≤ s) :
        evaluate c (areaWeight s) = bodyVolume (L bodyA) +
          s * volume.real (PlanarExtrusion.projection
            ((projectionFrame 2 0) '' (L bodyA : Set ThreeSpace))) := by
      rw [hK, ← hKL.volumeFunction_eq]
      · exact slice_affine L hL s hs
      · intro i
        apply add_nonneg (unitWeight_nonneg bodyA i)
        simp only [Pi.single_apply]
        split <;> simp_all
    have e0 := ev 0 (by norm_num)
    have e1 := ev 1 (by norm_num)
    have e2 := ev 2 (by norm_num)
    have e3 := ev 3 (by norm_num)
    have area := cond.area_value
    have w0 : areaWeight 0 = unitWeight bodyA := by simp [areaWeight]
    have w1 : areaWeight 1 = unitWeight bodyA + unitWeight e₃ := by rw [areaWeight,unitWeight_eq_single e₃]
    rw [← w1, ← w0] at area
    rw [af lam h₀ h₁,palomarAngle_eq_source,← ha]
    linarith [slice_coefficient c β hβ]
  · simp only [VolumePolynomials.PalomarForcedSet, palomarSegmentSeries_eq_source,
      palomarAngle_eq_source, palomarIsExposedEdge_eq_source]
    refine ⟨feasible_iff_area_graph, ?_, ?_, ofReal_realAreaSeries angle,
      theorem_7_3_analytic.1, theorem_7_3_analytic.2.1, theorem_7_3_analytic.2.2.1,
      theorem_7_3_analytic.2.2.2, theorem_7_3_transcendentalRatFunc⟩
    · intro lam a c K hreal hcond
      obtain ⟨h₀,h₁,hcopy,hnon⟩ := every_realization_forced lam a c K hreal hcond
      exact ⟨h₀,h₁, by simpa only [forcedBody_carrier] using hcopy,
        affineCopy_infinitely_many_exposed_edges lam h₀ h₁ hcopy, hnon⟩
    · intro lam h₀ h₁
      simpa only [forcedBody_carrier] using And.intro
        (forcedBody_infinitely_many_exposed_edges lam h₀ h₁) (forcedBody_not_semialgebraic lam h₀ h₁)

theorem exists_no_semialgebraic_realization :
    ∃ c : Coefficients 9 3, c ∈ VolumeLocus 9 3 ∧
      ∀ K : Fin 9 → Body 3, Realizes K c →
        ¬ TauCeti.IsSemialgebraic (K bodyA : Set ThreeSpace) := VolumePolynomials.Holonomy.exists_no_semialgebraic_realization

end PalomarVolumePolynomials
