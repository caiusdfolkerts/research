module

public import HeineShephard.Planar.AdmissibleRealization

/-! Lemma 5.1 with the exact convolution identity of measures and triple mixed volume. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace HeineShephard.Interaction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges PlanarInteraction
open HeineShephard.Planar

open scoped Matrix ComplexConjugate

theorem finite_swapRows (ρ : Slope) [∀ i j, IsFiniteMeasure (ρ i j)]
    (i j : Fin 2) : IsFiniteMeasure (swapRows ρ i j) := by unfold swapRows; infer_instance

theorem swapped_fourier (ρ σ : Slope) [∀ i j, IsFiniteMeasure (ρ i j)]
    [∀ i j, IsFiniteMeasure (σ i j)] (ξ : ℝ) :
    slopeFourierMatrix (swapRows (starConv ρ σ)) ξ =
      cornerSwapMatrix * (slopeFourierMatrix ρ ξ)ᴴ * slopeFourierMatrix σ ξ := by
  rw [Matrix.mul_assoc, ← slopeFourier_starConv]
  ext i j
  rw [cornerSwapMatrix_mul]
  rfl

/-- Equation (5.4), with a single `Q` valid for every `A`. -/
def InteractionLaw (B C Q : Shape) : Prop :=
  IsInteraction B C Q ∧ corners Q = swapRows (starConv (corners B) (corners C))

variable {B C Q : Shape}

theorem InteractionLaw.translate (hq : InteractionLaw B C Q) (v : Plane) :
    InteractionLaw B C (translateBody v Q) :=
  ⟨hq.1.translate v,(corners_translate Q v).trans hq.2⟩

theorem finite_law {ι κ : Type} [Fintype ι] [Fintype κ] {b : ι → Plane} {c : κ → Plane}
    (hb : Represents B b) (hc : Represents C c)
    (hB : UnitWidths B) (hC : UnitWidths C) : ∃ Q, InteractionLaw B C Q := by
  obtain ⟨Q,hw,hh,ht,_,hq⟩ := finite_interaction_body hb hc hB.1 hB.2 hC.1 hC.2
  refine ⟨Q,⟨hw,hh,ht⟩,?_⟩
  rw [corners_polygon hq, corners_polygon hb,corners_polygon hc]
  let := finite_starConv (cornerMatrix b) (cornerMatrix c)
  let := finite_swapRows (starConv (cornerMatrix b) (cornerMatrix c))
  exact charFun_ext fun ξ => (completed_productEdges_fourier b c ξ).trans
    (swapped_fourier _ _ ξ).symm

theorem continuous_star_charFun (i j : Fin 2) (ξ : ℝ) :
    Continuous (fun p : Shape × Shape =>
      charFun (swapRows (starConv (corners p.1) (corners p.2)) i j) ξ) := by
  change Continuous (fun p : Shape × Shape =>
    slopeFourierMatrix (starConv (corners p.1) (corners p.2)) ξ (flipCorner i) j)
  simp_rw [slopeFourier_starConv]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,slopeFourierMatrix]
  exact continuous_finsetSum _ fun k _ =>
    (((continuous_corner_charFun k (flipCorner i) ξ).comp continuous_fst).star).mul
      ((continuous_corner_charFun k j ξ).comp continuous_snd)

theorem law_limit {p q : ℕ → Shape} (hp : Tendsto p atTop (𝓝 B))
    (hq : Tendsto q atTop (𝓝 C))
    (h : ∀ n, ∃ Q, InteractionLaw (p n) (q n) Q) : ∃ Q, InteractionLaw B C Q := by
  choose u hu using h
  choose v hv using fun n => (u n).nonempty
  let r (n : ℕ) := translateBody (-(v n)) (u n)
  have hr (n) : InteractionLaw (p n) (q n) (r n) := (hu n).translate _
  have hs (n) : r n ∈ centeredUnitBodies :=
    ⟨zero_mem_translateBody_neg (hv n), (hr n).1.1,(hr n).1.2.1⟩
  obtain ⟨Q,hQ,φ,hφ,ht⟩ := isCompact_centeredUnitBodies.tendsto_subseq hs
  have hm := (hp.comp hφ.tendsto_atTop).prodMk_nhds (hq.comp hφ.tendsto_atTop)
  refine ⟨Q,⟨hQ.2.1,hQ.2.2,?_⟩,?_⟩
  · intro A
    exact tendsto_nhds_unique_of_eventuallyEq
      (((continuous_triple A).continuousAt.tendsto.comp hm).const_mul (6 : ℝ))
      (((continuous_mixedArea_right A).continuousAt.tendsto.comp ht).const_mul (2:ℝ))
      (.of_forall fun n => (hr (φ n)).1.2.2 A)
  · let := finite_starConv (corners B) (corners C)
    let := finite_swapRows (starConv (corners B) (corners C))
    apply charFun_ext
    intro ξ
    ext i j
    apply tendsto_nhds_unique_of_eventuallyEq
      ((continuous_corner_charFun i j ξ).continuousAt.tendsto.comp ht)
      ((continuous_star_charFun i j ξ).continuousAt.tendsto.comp hm)
    exact .of_forall fun n => congrArg (fun ρ : Slope => charFun (ρ i j) ξ) (hr (φ n)).2

theorem positive_law (hB : UnitWidths B) (hC : UnitWidths C)
    (hb : 0 < volume.real (B : Set Plane)) (hc : 0 < volume.real (C : Set Plane)) :
    ∃ Q, InteractionLaw B C Q := by
  obtain ⟨p,hu,hp⟩ := exists_unit_polygon_sequence B hb hB.1 hB.2
  obtain ⟨q,hv,hq⟩ := exists_unit_polygon_sequence C hc hC.1 hC.2
  apply law_limit hp hq
  intro n
  obtain ⟨_,b,he⟩ := exists_representation (p n) (hu n).1 (hu n).2.2.2.2
  obtain ⟨_,c,hf⟩ := exists_representation (q n) (hv n).1 (hv n).2.2.2.2
  exact finite_law he hf ⟨(hu n).2.2.1,(hu n).2.2.2.1⟩ ⟨(hv n).2.2.1,(hv n).2.2.2.1⟩

/-- Lemma 5.1. This includes segments as inputs. -/
theorem interaction_law (hB : UnitWidths B) (hC : UnitWidths C) :
    ∃ Q, InteractionLaw B C Q := by
  apply law_limit (squareThickening_tendsto B) (squareThickening_tendsto C)
  intro n
  have ht := small_step n
  exact positive_law (squareThickening_widths B hB.1 hB.2 ⟨ht.1.le,ht.2⟩)
    (squareThickening_widths C hC.1 hC.2 ⟨ht.1.le,ht.2⟩)
    (squareThickening_area_pos B ht) (squareThickening_area_pos C ht)

theorem interaction_energy (hB : UnitWidths B) (hC : UnitWidths C)
    (hQ : IsInteraction B C Q) : I (starConv (corners B) (corners C)) = energy Q := by
  obtain ⟨P,hP,hρ⟩ := interaction_law hB hC
  rw [← I_swapRows,← hρ,corners_energy ⟨hP.1,hP.2.1⟩,energy,energy,interaction_area_unique hP hQ]

end HeineShephard.Interaction
