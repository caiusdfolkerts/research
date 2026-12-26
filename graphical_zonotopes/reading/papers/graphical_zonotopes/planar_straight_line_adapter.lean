module

public import Papers.GraphicalZonotopes.PathPlanarity
public import Papers.GraphicalZonotopes.PlanarDrawing
public import Mathlib.Topology.Algebra.Affine

@[expose] public section
noncomputable section
open scoped Classical Graph
namespace GraphicalZonotopes

/-- A literal noncrossing straight-line drawing gives an ordinary drawing by
simple continuous arcs. The two real-plane representations are related by an
explicit continuous linear equivalence. -/
theorem HasPlaneStraightLineDrawing.hasPlaneDrawing {V : Type*} {G : SimpleGraph V}
    (hG : HasPlaneStraightLineDrawing G) : HasPlaneDrawing G := by
  obtain ⟨p, hp, hvertex, hcross⟩ := hG
  let L : (Fin 2 → ℝ) ≃L[ℝ] Schoenflies.Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let q := L ∘ p
  have hq : Function.Injective q := L.injective.comp hp
  let A (d : G.Dart) := L '' segment ℝ (p d.fst) (p d.snd)
  refine ⟨q, hq, Exists.imp (fun _ h ↦ h.1)
    ((PlaneDrawing.exists_isDrawing_iff_dartArcs G q hq A).mpr ⟨?_, ?_, ?_, ?_⟩)⟩
  · intro d
    refine ⟨fun t ↦ L (AffineMap.lineMap (p d.fst) (p d.snd) t),
      (L.continuous.comp AffineMap.lineMap_continuous).continuousOn,
      (L.injective.comp (AffineMap.lineMap_injective ℝ (fun h ↦ d.adj.ne (hp h)))).injOn,
      ?_, by simp [q], by simp [q]⟩
    unfold A
    rw [segment_eq_image_lineMap, Set.image_image]
  · intro d
    exact congrArg (L '' ·) (segment_symm ℝ _ _)
  · rintro d w ⟨x, hx, he⟩
    obtain rfl : x = p w := L.injective he
    by_contra! h
    exact hvertex _ _ _ d.adj h.1 h.2 hx
  · rintro d b hne z ⟨⟨x, hx, rfl⟩, ⟨y, hy, he⟩⟩
    have hyx : y = x := L.injective he
    subst y
    rcases hcross _ _ _ _ d.adj b.adj x hx hy with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨w, _, _, rfl⟩
    · exact (hne (SimpleGraph.dart_edge_eq_mk'_iff'.mpr (Or.inl ⟨hu, hv⟩))).elim
    · exact (hne (SimpleGraph.dart_edge_eq_mk'_iff'.mpr (Or.inr ⟨hu, hv⟩))).elim
    · exact ⟨w, rfl⟩

/-- The previously checked explicit straight-line sharpness family is planar
under exactly the same ordinary-arc definition used in the planar corollaries. -/
theorem PathDrawing.path_hasPlaneDrawing (n : ℕ) : HasPlaneDrawing (Path.graph n) :=
  (PathDrawing.path_plane_drawing n).hasPlaneDrawing

end GraphicalZonotopes
