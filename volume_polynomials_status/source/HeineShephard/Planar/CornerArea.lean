module

public import HeineShephard.Planar.Minkowski

/-! The area identities (5.3), independence of tangent choice, and weak continuity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace HeineShephard.Interaction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges PlanarInteraction
open HeineShephard.Planar

variable {K L : Shape} {τ υ : FiniteMeasure Dir}

theorem Tangent.mixed (h : Tangent K τ) (g : Tangent L υ) :
    2 * mixedArea volume K L =
      width K * height L + height K * width L - bracket (cornerPush τ) (cornerPush υ) := by
  obtain ⟨p,φ,hφ,he,hp⟩ := h.approximation
  obtain ⟨q,ψ,hψ,hf,hq⟩ := g.approximation
  have h₁ := (continuous_mixedArea_pair.continuousAt.tendsto.comp
    (hp.prodMk_nhds hq)).const_mul (2 : ℝ)
  have h₂ := (((continuous_width.continuousAt.tendsto.comp hp).mul
    (continuous_height.continuousAt.tendsto.comp hq)).add
    ((continuous_height.continuousAt.tendsto.comp hp).mul
      (continuous_width.continuousAt.tendsto.comp hq))).sub
    (push_bracket_limit (h.balance.weak_limit.comp hφ.tendsto_atTop)
      (g.balance.weak_limit.comp hψ.tendsto_atTop))
  apply tendsto_nhds_unique_of_eventuallyEq h₁ h₂
  apply Eventually.of_forall
  intro n
  simpa only [Function.comp_def,cornerPush_polygon,bracket,pairing_inner,
    cornerPairing_eq_matrix_inner] using (he n).mixedArea_identity (hf n)

theorem Tangent.self (h : Tangent K τ) :
    I (cornerPush τ) = 2 * (width K * height K - volume.real (K : Set Plane)) := by
  have ht := h.mixed h
  rw [mixedArea_diagonal volume plane_finrank] at ht
  unfold I
  linarith

theorem Tangent.unique_corners (h : Tangent K τ) (g : Tangent K υ) :
    cornerPush τ = cornerPush υ := by
  apply bracket_ext
  have ht := h.mixed g
  rw [mixedArea_diagonal volume plane_finrank] at ht
  rw [h.self,g.self]
  linarith

theorem Tangent.corners_eq (h : Tangent K τ) : corners K = cornerPush τ :=
  (tangent_spec K).unique_corners h

theorem corners_polygon {ι : Type} [Fintype ι] {e : ι → Plane} (he : Represents K e) :
    corners K = cornerMatrix e := (polygon_tangent he).corners_eq.trans (cornerPush_polygon e)

theorem corners_mixed (K L : Shape) :
    2 * mixedArea volume K L =
      width K * height L + height K * width L - bracket (corners K) (corners L) :=
  (tangent_spec K).mixed (tangent_spec L)

theorem corners_self (K : Shape) :
    I (corners K) = 2 * (width K * height K - volume.real (K : Set Plane)) :=
  (tangent_spec K).self

theorem corners_energy (h : UnitWidths K) : I (corners K) = energy K := by
  rw [corners_self, h.1,h.2,one_mul,energy]

theorem corners_translate (K : Shape) (v : Plane) :
    corners (translateBody v K) = corners K := by
  apply Tangent.corners_eq
  intro A
  rw [mixedArea_translate_right]
  exact tangent_spec K A

theorem continuous_corners (i j : Fin 2) :
    Continuous (fun K => asFinite (corners K i j)) := by
  rw [continuous_iff_continuousAt]
  intro K
  apply tendsto_of_subseq_tendsto
  intro p hp
  obtain ⟨τ,hτ,φ,_,ht⟩ := tangent_subsequence hp (fun n => tangent_spec (p n))
  refine ⟨φ,?_⟩
  have hu : asFinite (corners K i j) = asFinite (cornerPush τ i j) :=
    Subtype.ext (congrFun (congrFun hτ.corners_eq i) j)
  convert! weak_push ht i j using 1
  exact congrArg 𝓝 hu

theorem continuous_corner_charFun (i j : Fin 2) (ξ : ℝ) :
    Continuous (fun K => charFun (corners K i j) ξ) := by
  rw [continuous_iff_continuousAt]
  exact fun K => weak_charFun ((continuous_corners i j).tendsto K) ξ

end HeineShephard.Interaction
