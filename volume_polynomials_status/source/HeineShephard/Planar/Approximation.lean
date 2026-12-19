module

public import HeineShephard.Planar.Regroup
public import VolumePolynomials.MixedVolumeMonotonicity
public import VolumePolynomials.PlanarApproximation

/-! # Passage from finite representations to arbitrary planar bodies

The finite matrix criterion is closed by the compact windows of normalized
edge codes. We thicken finite hulls by an arbitrarily small full-dimensional
finite hull, then pass from finite hulls to every compact convex tuple.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset MeasureTheory Filter
open VolumePolynomials VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarEdges VolumePolynomials.PolytopeGeometry
open scoped Pointwise Topology
namespace HeineShephard.Planar

variable {n : ℕ} {B : Mat n}

/-- No restrictions are needed on the ranks of matrices before passage to the limit. -/
theorem boundary_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {A : α → Mat n}
    (hlim : Tendsto A l (𝓝 B))
    (ha : ∀ᶠ x in l, ∃ s t, Nonempty (Boundary (A x) s t)) :
    ∃ s t, Nonempty (Boundary B s t) := by
  let C := 4 * mass B + 1
  have hm : Tendsto (fun x => 4 * mass (A x)) l (𝓝 (4 * mass B)) :=
    (continuous_mass.continuousAt.tendsto.comp hlim).const_mul _
  apply boundary_of_window (C := C)
  apply (isCompact_window n C).isClosed.mem_of_tendsto hlim
  filter_upwards [ha, hm.eventually (gt_mem_nhds (show 4 * mass B < C by unfold C; linarith))]
    with x hx hc
  obtain ⟨_, _, ⟨P⟩⟩ := hx
  exact P.mem_window hc.le

theorem continuous_mixedMatrix : Continuous (mixedMatrix (n := n)) := by
  apply continuous_matrix
  intro i j
  have hp : Continuous (fun K : Tuple n => (K i, K j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  simp only [mixedMatrix_apply]
  exact Continuous.comp' (f := fun K : Tuple n => (K i, K j))
    (g := fun p : PlanarBody × PlanarBody => mixedArea volume p.1 p.2)
    PlanarInteraction.continuous_mixedArea_pair hp

theorem finiteHull_boundary (K : Tuple n) (hK : ∀ i, IsFiniteHull (K i : Set Point)) :
    ∃ s t, Nonempty (Boundary (mixedMatrix K) s t) := by
  obtain ⟨Q, hQ, hQint⟩ := exists_finiteHull_with_zero_interior (E := Point)
  let P (r : ℝ) : Tuple n := fun i => K i + r • Q
  have hc : Continuous P := continuous_pi fun _ => continuous_const.add (continuous_id.smul continuous_const)
  have hzero : P 0 = K := by ext1 i; simp [P]
  have hlim : Tendsto (fun r => mixedMatrix (P r)) (𝓝[>] 0) (𝓝 (mixedMatrix K)) := by
    simpa only [ContinuousWithinAt, Function.comp_def, hzero] using
      (continuous_mixedMatrix.comp hc).continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)
  apply boundary_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrpos : 0 < r := hr
  apply represented_boundary
  intro i
  apply exists_representation_of_interior _ ((hK i).add (hQ.smul r))
  obtain ⟨p, hp⟩ := (K i).nonempty
  have hsub : p +ᵥ (r • (Q : Set Point)) ⊆ (P r i : Set Point) := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨p, hp, q, hq, rfl⟩
  refine ⟨p, interior_mono hsub ?_⟩
  rw [interior_vadd, interior_smul₀ hrpos.ne']
  exact ⟨0, ⟨0, hQint, by simp⟩, add_zero _⟩

theorem mixedMatrix_boundary (K : Tuple n) :
    ∃ s t, Nonempty (Boundary (mixedMatrix K) s t) := by
  obtain ⟨P, hP, hlim⟩ := mem_closure_iff_seq_limit.mp
    (dense_finiteHullBodyTuples (E := Point) n K)
  apply boundary_of_tendsto (continuous_mixedMatrix.continuousAt.tendsto.comp hlim)
  exact Eventually.of_forall fun i => finiteHull_boundary (P i) (hP i)

theorem mixedMatrix_gram (K : Tuple n) (hn : 0 < n) :
    OrderedGram (mixedMatrix K) := by
  obtain ⟨_, _, ⟨P⟩⟩ := mixedMatrix_boundary K
  exact P.orderedGram hn

theorem OrderedGram.boundary (h : OrderedGram B) : ∃ s t, s + t ≤ N n ∧ Nonempty (Boundary B s t) := by
  obtain ⟨k, hk, ⟨D⟩⟩ := h.states
  obtain ⟨s, t, he, P⟩ := D.boundary
  exact ⟨s, t, he.trans_le hk, P⟩

theorem OrderedGram.realize (h : OrderedGram B) : ∃ K : Tuple n, mixedMatrix K = B := by
  obtain ⟨_, _, _, ⟨P⟩⟩ := h.boundary
  obtain ⟨K, _, hK⟩ := P.realize
  exact ⟨K, hK⟩

theorem mixedMatrix_iff_orderedGram (hn : 0 < n) :
    (∃ K : Tuple n, mixedMatrix K = B) ↔ OrderedGram B := by
  refine ⟨?_, OrderedGram.realize⟩
  rintro ⟨K, rfl⟩
  exact mixedMatrix_gram K hn

end HeineShephard.Planar
