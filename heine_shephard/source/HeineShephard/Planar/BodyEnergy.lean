module

public import VolumePolynomials.NormalizedThreshold

/-! # The compact interaction graph of actual unit-width bodies -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped Pointwise Topology
namespace HeineShephard.Interaction

open PlanarMixedForm PlanarExtrusion PlanarCorner PlanarInteraction

abbrev Shape := ConvexBody Plane

def UnitWidths (K : Shape) := width K = 1 ∧ height K = 1

def energy (K : Shape) := 2 * (1 - volume.real (K : Set Plane))

theorem continuous_energy : Continuous energy :=
  continuous_const.mul (continuous_const.sub (continuous_convexBody_realMeasure volume))

theorem energy_translate (K : Shape) (v : Plane) :
    energy (translateBody v K) = energy K := by unfold energy; rw [area_translate]

theorem energy_range {K : Shape} (h : UnitWidths K) : energy K ∈ Icc (0:ℝ) 2 := by
  have hu := area_le_width_mul_height K
  rw [h.1,h.2,one_mul] at hu
  unfold energy
  exact ⟨mul_nonneg (by norm_num) (sub_nonneg.mpr hu),by
    linarith only [measureReal_nonneg (μ := volume) (s := (K : Set Plane))]⟩

theorem energy_exists {e : ℝ} (h : e ∈ Icc (0:ℝ) 2) :
    ∃ K : Shape, UnitWidths K ∧ energy K = e := by
  let K : Shape := PlanarCorner.segmentBody (1,1)
  have hw : width K = 1 := by
    unfold K
    rw [← twice_mixedArea_unitY,unitY,twice_mixedArea_segment]
    change volume.real (determinant (0,1) '' centeredSegment (1,1)) = 1
    rw [length_determinant_centeredSegment]
    norm_num [determinant]
  have hh : height K = 1 := by
    unfold K
    rw [← twice_mixedArea_unitX,unitX,twice_mixedArea_segment]
    change volume.real (determinant (1,0) '' centeredSegment (1,1)) = 1
    rw [length_determinant_centeredSegment]
    norm_num [determinant]
  have h0 : energy (squareThickening K 0) = 2 := by
    simp [squareThickening,body_zero_smul,energy,K,area_segmentBody]
  have h1 : energy (squareThickening K 1) = 0 := by
    simp [squareThickening,body_zero_smul,energy,unitSquare_area]
  have hc : Continuous (fun t => energy (squareThickening K t)) :=
    continuous_energy.comp (by unfold squareThickening; fun_prop)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hc.continuousOn
    (show e ∈ Icc _ _ from ⟨h1.trans_le h.1,h.2.trans_eq h0.symm⟩)
  exact ⟨_, squareThickening_widths K hw hh ht, he⟩

def BodyRegion (e f z : ℝ) : Prop :=
  ∃ B C Q : Shape, UnitWidths B ∧ UnitWidths C ∧ IsInteraction B C Q ∧
    energy B = e ∧ energy C = f ∧ energy Q = z

def bodyJ (e f : ℝ) := sSup {z : ℝ | BodyRegion e f z}

variable {e f z : ℝ}

theorem BodyRegion.range (h : BodyRegion e f z) : z ∈ Icc (0:ℝ) 2 := by
  obtain ⟨_,_,_,_,_,hQ,_,_,rfl⟩ := h
  exact energy_range ⟨hQ.1,hQ.2.1⟩

theorem BodyRegion.nonempty (he : e ∈ Icc (0:ℝ) 2) (hf : f ∈ Icc (0:ℝ) 2) :
    {z : ℝ | BodyRegion e f z}.Nonempty := by
  obtain ⟨B,hB,rfl⟩ := energy_exists he
  obtain ⟨C,hC,rfl⟩ := energy_exists hf
  obtain ⟨Q,hQ,_⟩ := proposition_4_3 B C hB.1 hB.2 hC.1 hC.2
  exact ⟨_, B,C,Q,hB,hC,hQ,rfl,rfl,rfl⟩

def carrier : Set (Shape × Shape × Shape) :=
  (centeredUnitBodies ×ˢ centeredUnitBodies ×ˢ centeredUnitBodies) ∩
    ⋂ A : Shape, {t | 6 * triple A t.1 t.2.1 = 2 * mixedArea volume A t.2.2}

theorem carrier_compact : IsCompact carrier := by
  have h := isCompact_centeredUnitBodies
  apply (h.prod (h.prod h)).inter_right
  apply isClosed_iInter
  intro A
  have h1 : Continuous (fun t : Shape × Shape × Shape => (6:ℝ) * triple A t.1 t.2.1) :=
    continuous_const.mul (Continuous.comp' (f := fun t : Shape × Shape × Shape => (t.1,t.2.1))
      (g := fun p : Shape × Shape => triple A p.1 p.2) (continuous_triple A)
      (show Continuous (fun t : Shape × Shape × Shape => (t.1,t.2.1)) from
        continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have h2 : Continuous (fun t : Shape × Shape × Shape => (2:ℝ) * mixedArea volume A t.2.2) :=
    continuous_const.mul (Continuous.comp' (f := fun t : Shape × Shape × Shape => t.2.2)
      (g := fun q : Shape => mixedArea volume A q) (continuous_mixedArea_right A)
      (show Continuous (fun t : Shape × Shape × Shape => t.2.2) from
        continuous_snd.comp continuous_snd))
  exact isClosed_eq h1 h2

def record (t : Shape × Shape × Shape) := (energy t.1, energy t.2.1, energy t.2.2)

theorem BodyRegion.iff_record :
    BodyRegion e f z ↔ (e,f,z) ∈ record '' carrier := by
  constructor
  · rintro ⟨B,C,Q,hB,hC,hQ,rfl,rfl,rfl⟩
    obtain ⟨b,hb⟩ := B.nonempty
    obtain ⟨c,hc⟩ := C.nonempty
    obtain ⟨q,hq⟩ := Q.nonempty
    refine ⟨(translateBody (-b) B, translateBody (-c) C, translateBody (-q) Q),
      ⟨⟨⟨zero_mem_translateBody_neg hb,?_,?_⟩,
        ⟨zero_mem_translateBody_neg hc,?_,?_⟩,
        ⟨zero_mem_translateBody_neg hq,?_,?_⟩⟩,?_⟩,?_⟩
    · exact (width_translate _ _).trans hB.1
    · exact (height_translate _ _).trans hB.2
    · exact (width_translate _ _).trans hC.1
    · exact (height_translate _ _).trans hC.2
    · exact (width_translate _ _).trans hQ.1
    · exact (height_translate _ _).trans hQ.2.1
    · apply mem_iInter.mpr
      intro A
      have ht := triple_translate A B C 0 (-b) (-c)
      rw [translateBody_zero] at ht
      change 6 * triple A (translateBody (-b) B) (translateBody (-c) C) =
        2 * mixedArea volume A (translateBody (-q) Q)
      rw [ht,mixedArea_translate_right]
      exact hQ.2.2 A
    · simp [record,energy_translate]
  · rintro ⟨⟨B,C,Q⟩,⟨⟨hB,hC,hQ⟩,hh⟩,he⟩
    simp only [record,Prod.mk.injEq] at he
    exact ⟨B,C,Q,hB.2,hC.2,⟨hQ.2.1,hQ.2.2,fun A => mem_iInter.mp hh A⟩,
      he.1,he.2.1,he.2.2⟩

theorem body_region_compact : IsCompact {x : ℝ × ℝ × ℝ | BodyRegion x.1 x.2.1 x.2.2} := by
  have hc : Continuous record :=
    (continuous_energy.comp continuous_fst).prodMk
      ((continuous_energy.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_energy.comp (continuous_snd.comp continuous_snd)))
  simpa only [show {x : ℝ × ℝ × ℝ | BodyRegion x.1 x.2.1 x.2.2} = record '' carrier from
    Set.ext fun _ => BodyRegion.iff_record] using carrier_compact.image hc

theorem body_fiber_compact (e f : ℝ) : IsCompact {z : ℝ | BodyRegion e f z} := by
  have hc : Continuous (fun z : ℝ => (e,f,z)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  exact isCompact_Icc.of_isClosed_subset (body_region_compact.isClosed.preimage hc)
    (fun _ h => BodyRegion.range h)

theorem bodyJ_attained (he : e ∈ Icc (0:ℝ) 2) (hf : f ∈ Icc (0:ℝ) 2) :
    BodyRegion e f (bodyJ e f) :=
  (body_fiber_compact e f).sSup_mem (BodyRegion.nonempty he hf)

theorem BodyRegion.le (h : BodyRegion e f z) : z ≤ bodyJ e f :=
  le_csSup (body_fiber_compact e f).bddAbove h

end HeineShephard.Interaction
