module

public import HeineShephard.Planar.TangentAtoms

/-! Planar Minkowski existence, allowing measures supported on a line and the zero measure. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace HeineShephard.Interaction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges PlanarInteraction
open HeineShephard.Planar

open Plucker

theorem centered_polygon {ι : Type} [Fintype ι] {e : ι → Plane} (h : ∑ k, e k = 0) :
    ∃ P : Shape, (0 : Plane) ∈ P ∧ Represents P e := by
  have hb : Planar.Balanced (n := 1) (fun _ => e) := fun _ =>
    ⟨by simpa [Prod.fst_sum] using congrArg Prod.fst h,by simpa [Prod.snd_sum] using congrArg Prod.snd h⟩
  obtain ⟨K,hK,_⟩ := hb.realize
  obtain ⟨p,hp⟩ := (K 0).nonempty
  exact ⟨_,zero_mem_translateBody_neg hp,(hK 0).translate _⟩

theorem centered_bound {P : Shape} (h : (0:Plane) ∈ P) {R : ℝ}
    (hw : width P ≤ R) (hh : height P ≤ R) :
    (P : Set Plane) ⊆ Icc (-R,-R) (R,R) := by
  intro p hp
  have hx : |p.1| ≤ R := by
    have h' := chord_le (polygon_seg (0,1)) hp h
    rw [sub_zero,M_seg_seg,show M P (segmentBody (0,1)) = width P from twice_mixedArea_unitY P] at h'
    simpa [determinant] using h'.trans hw
  have hy : |p.2| ≤ R := by
    have h' := chord_le (polygon_seg (1,0)) hp h
    rw [sub_zero,M_seg_seg,show M P (segmentBody (1,0)) = height P from twice_mixedArea_unitX P] at h'
    simpa [determinant] using h'.trans hh
  exact ⟨⟨(abs_le.mp hx).1,(abs_le.mp hy).1⟩,⟨(abs_le.mp hx).2,(abs_le.mp hy).2⟩⟩

/-- Hausdorff and weak approximation simultaneously. -/
def Approximation (K : Shape) (τ : FiniteMeasure Dir) : Prop :=
  ∃ p : ℕ → Shape, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    (∀ n, Represents (p n) (finiteList τ (φ n))) ∧ Tendsto p atTop (𝓝 K)

variable {τ : FiniteMeasure Dir} {K : Shape}

theorem Balanced.polygon_approximation (h : Balanced τ) :
    ∃ K, Tangent K τ ∧ Approximation K τ := by
  choose p hp he using fun n => centered_polygon (finiteList_sum τ n)
  have hx := dir_limit h.weak_limit (f := fun v => |v.val.1|) (by fun_prop)
  have hy := dir_limit h.weak_limit (f := fun v => |v.val.2|) (by fun_prop)
  let X := ∫ v, |v.val.1| ∂(τ : Measure Dir)
  let Y := ∫ v, |v.val.2| ∂(τ : Measure Dir)
  let R := max X Y + 1
  have hb : ∀ᶠ n in atTop, (0 : Plane) ∈ p n ∧ (p n : Set Plane) ⊆ Icc (-R,-R) (R,R) := by
    filter_upwards [hx.eventually (gt_mem_nhds (show X < R from
      (le_max_left _ _).trans_lt (lt_add_one _))), hy.eventually (gt_mem_nhds
        (show Y < R from (le_max_right _ _).trans_lt (lt_add_one _)))] with n hn hm
    have ht := (polygon_tangent (he n)).variation
    have h₁ := ht.1.symm.trans_lt hn
    have h₂ := ht.2.symm.trans_lt hm
    exact ⟨hp n,centered_bound (hp n) (by linarith [show 0 ≤ width (p n) from measureReal_nonneg])
      (by linarith [show 0 ≤ height (p n) from measureReal_nonneg])⟩
  obtain ⟨K,_,φ,hφ,hK⟩ := (isCompact_bodies_in_compact (E := Plane)
    (isCompact_Icc (a := ((-R,-R) : Plane)) (b := (R,R)))).tendsto_subseq' (x := p) hb.frequently
  exact ⟨K, tangent_limit (h.weak_limit.comp hφ.tendsto_atTop) hK
    (.of_forall fun n => polygon_tangent (he (φ n))), _,φ,hφ,fun n => he (φ n),hK⟩

theorem minkowski_existence (τ : FiniteMeasure Dir) : (∃ K, Tangent K τ) ↔ Balanced τ :=
  ⟨by rintro ⟨K,h⟩; exact h.balance,fun h => by
    obtain ⟨K,hK,_⟩ := h.polygon_approximation
    exact ⟨K,hK⟩⟩

theorem Tangent.approximation (h : Tangent K τ) : Approximation K τ := by
  obtain ⟨L,hL,p,φ,hφ,he,hp⟩ := h.balance.polygon_approximation
  obtain ⟨v,rfl⟩ := eq_translate_of_mixedArea_eq K L fun A =>
    mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) ((h A).trans (hL A).symm)
  exact ⟨fun n => translateBody v (p n), φ,hφ,fun n => (he n).translate v,
    tendsto_const_nhds.add hp⟩

end HeineShephard.Interaction
