module
public import Rigidity.ImageDimension
public import Rigidity.OrbitComponents

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Framework
open Set Module
open scoped RealInnerProductSpace
variable {d : ℕ} {V F : Type*} (P : Framework d V F) {g : HomMatrix d}

theorem image_convex [Fintype V] (h : P.ConvexRealization) (hg : P.Admissible g) :
    (P.projectiveImage g).ConvexRealization := by
  let Q := P.projectiveImage g
  obtain ⟨_,span,vertices,edges,labels,facets,complete⟩ := h
  have ne : Nonempty V := by
    by_contra! empty
    have e : range P.p = ∅ := by simpa using empty
    rw [(affineSpan_eq_bot ℝ).mpr e] at span
    exact bot_ne_top span
  have full : vectorSpan ℝ (range P.p) = ⊤ := by
    rw [← direction_affineSpan, span, AffineSubspace.direction_top]
  have rank : finrank ℝ (vectorSpan ℝ (range P.p)) = d := by
    rw [full]; simp [Space]
  have transfer (S : Set V) (hs : S.Nonempty) :
      (∃ n, P.supportVertices n = S) ↔ ∃ n, Q.supportVertices n = S := by
    obtain ⟨i,hi⟩ := hs
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨_, P.image_support hg n hi⟩
    · rintro ⟨n,rfl⟩
      exact ⟨_, P.preimage_support hg n hi⟩
  have vertex (i : V) := (transfer {i} (singleton_nonempty i)).mp (vertices i)
  refine ⟨?_, ?_, vertex, ?_, labels, ?_, ?_⟩
  · intro i j he
    obtain ⟨n,hn⟩ := vertex i
    have hi : i ∈ Q.supportVertices n := hn.symm ▸ mem_singleton i
    have hj : j ∈ Q.supportVertices n := fun k => (hi k).trans (le_of_eq (by rw [show Q.p i = Q.p j from he]))
    exact (Set.mem_singleton_iff.mp (hn ▸ hj)).symm
  · have nt : (affineSpan ℝ (range Q.p) : Set (Space d)).Nonempty :=
      (range_nonempty Q.p).mono (subset_affineSpan ℝ _)
    apply (AffineSubspace.direction_eq_top_iff_of_nonempty nt).mp
    rw [direction_affineSpan]
    apply Submodule.eq_top_of_finrank_eq
    have dim := P.image_dimension hg univ univ_nonempty
    rw [image_univ, image_univ, rank] at dim
    exact dim.trans (by simp [Space])
  · intro i j
    exact (edges i j).trans (and_congr_right fun _ => transfer {i,j} (insert_nonempty _ _))
  · intro f
    obtain ⟨_,hf,hd⟩ := facets f
    have hr : P.root f ∈ P.facetLabels f := P.root_incident f
    let n := spatialPart (g⁻¹.transpose.mulVec (P.supportForm (P.a f) (P.root f)))
    have eq : Q.supportVertices n = P.facetLabels f :=
      (P.image_support hg _ (show P.root f ∈ P.supportVertices (P.a f) from hf ▸ hr)).trans hf.symm
    have nz : n ≠ 0 := by
      intro hn
      have all : P.facetLabels f = univ := by rw [← eq, hn]; ext; simp [supportVertices]
      rw [all, image_univ, rank] at hd
      omega
    change ‖‖n‖⁻¹ • n‖ = 1 ∧ P.facetLabels f = Q.supportVertices (‖n‖⁻¹ • n) ∧ _
    refine ⟨?_, ?_, (congrArg (· + 1) (P.image_dimension hg _ ⟨_,hr⟩)).trans hd⟩
    · simp [norm_smul, nz]
    · rw [← eq]
      ext i
      simp [supportVertices, real_inner_smul_left, mul_le_mul_iff_right₀ (inv_pos.mpr (norm_pos_iff.mpr nz))]
  · intro n hd
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ⟪n,Q.p j⟫) Finset.univ_nonempty
    have hs : (Q.supportVertices n).Nonempty := ⟨i, fun j => hi j (Finset.mem_univ _)⟩
    obtain ⟨a,ha⟩ := (transfer _ hs).mpr ⟨n,rfl⟩
    have dim := P.image_dimension hg _ hs
    obtain ⟨f,hf⟩ := complete a (by rw [ha, ← dim]; exact hd)
    exact ⟨f,hf.trans ha⟩

end ProjectiveRigidity.Framework

namespace ProjectiveRigidity

/-- The component assertion imposes no further hypotheses beyond orbit
rigidity in each dimension. -/
theorem allDimensions_iff_orbits :
    AllDimensionsAssertion ↔ ∀ d, 3 ≤ d → ProjectiveOrbitAssertion d := by
  refine ⟨fun h d hd => (h d hd).1, ?_⟩
  intro orbit d hd
  refine ⟨orbit d hd, ?_⟩
  intro n m P _
  exact P.component_of_orbit (orbit d hd n m) (fun Q h _ hg => Q.image_convex h hg)

end ProjectiveRigidity
