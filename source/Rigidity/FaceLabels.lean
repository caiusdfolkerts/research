module
public import Rigidity.RealizationPolytope

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

theorem vertex_le (i : V) (T : P.Face) : (P.vertexEquiv i).val ≤ T ↔ i ∈ T.val :=
  singleton_subset_iff

theorem site_vertex (i : V) : site (P.vertexEquiv i) = P.p i := by
  apply ext_inner_right ℝ
  intro x
  have eq := ratio_step (P.vertexEquiv i) ((vertex_le i _).mp le_rfl)
    (show i ∉ P.origin.val by exact notMem_empty _) (show x ∈ tangent P.origin by simp)
  rw [site_pair,← eq,ratio,slack,point_origin,inner_zero_right,sub_zero,div_one]

theorem adj_pair [Fintype V] (i j : V) (e : Adj (P.vertexEquiv i) (P.vertexEquiv j)) :
    i ≠ j ∧ ∃ T : P.Face, T.val = {i,j} := by
  obtain ⟨U,hu⟩ := e
  have ne := other_ne (P.vertexEquiv i) U
  rw [hu] at ne
  refine ⟨fun eq => ne (congrArg P.vertexEquiv eq.symm),U.val,?_⟩
  ext k
  rw [← vertex_le,mem_insert_iff,mem_singleton_iff]
  constructor
  · intro h
    have same := intermediate (P.vertexEquiv i) U h
    rw [hu] at same
    exact same.imp (fun e => P.vertexEquiv.injective e) (fun e => P.vertexEquiv.injective e)
  · rintro (rfl | rfl)
    · exact U.property.1
    · rw [← hu]
      exact other_le _ _

theorem full_flat (T : P.Face) (hd : dim T = 0) : flat T = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have h := rank_dim T
  rw [hd,add_zero] at h
  rw [show finrank ℝ (Space d) = d by simp [Space]]
  exact h

end ProjectiveRigidity.Polytope

namespace ProjectiveRigidity.Framework
open Module Set Polytope
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V F : Type*} [Fintype V] (P : Framework d V F)

variable (hd : 0 < d) (h : P.ConvexRealization)

theorem base_edge (i j : V) (e : Adj ((P.polarBase hd h).vertexEquiv i)
    ((P.polarBase hd h).vertexEquiv j)) : P.edge i j := by
  obtain ⟨ne,T,eq⟩ := adj_pair i j e
  exact (h.2.2.2.1 i j).mpr ⟨ne,point T,(P.base_support hd h T i (by simp [eq])).trans eq⟩

theorem top_nonempty (T : (P.polarBase hd h).Face) (hz : dim T = 0) :
    T.val.Nonempty := by
  by_contra he
  have e : T = (P.polarBase hd h).origin := Subtype.ext (not_nonempty_iff_eq_empty.mp he)
  rw [e,dim_origin] at hz
  exact hd.ne' hz

theorem top_directions (T : (P.polarBase hd h).Face) (hz : dim T = 0) :
    vectorSpan ℝ (P.p '' T.val) = (innerₗ _ (point T)).ker := by
  obtain ⟨i,hi⟩ := P.top_nonempty hd h T hz
  have eq (j : V) (hj : j ∈ T.val) : ⟪point T,P.centered j⟫ = 1 :=
    (real_inner_comm _ _).trans (on_plane hj)
  apply le_antisymm
  · rw [vectorSpan_eq_span_vsub_set_right ℝ (mem_image_of_mem P.p hi),Submodule.span_le]
    rintro _ ⟨_,⟨j,hj,rfl⟩,rfl⟩
    change ⟪point T,P.p j - P.p i⟫ = 0
    rw [← sub_sub_sub_cancel_right (P.p j) (P.p i) P.centroid,inner_sub_right,sub_eq_zero]
    exact (eq j hj).trans (eq i hi).symm
  intro v hv
  have hv' : v ∈ flat T := by rw [full_flat T hz]; trivial
  have aux (w : Space d) (hw : w ∈ flat T) :
      w - ⟪point T,w⟫ • P.centered i ∈ vectorSpan ℝ (P.p '' T.val) := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j,hj,rfl⟩ := hw
      change P.centered j - ⟪point T,P.centered j⟫ • P.centered i ∈ _
      rw [eq j hj,one_smul,centered,centered,sub_sub_sub_cancel_right]
      exact vsub_mem_vectorSpan ℝ (mem_image_of_mem P.p hj) (mem_image_of_mem P.p hi)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [inner_add_right,add_smul,add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [real_inner_smul_right,← smul_smul,← smul_sub]
      exact Submodule.smul_mem _ _ hx
  change ⟪point T,v⟫ = 0 at hv
  simpa only [hv,zero_smul,sub_zero] using aux v hv'

theorem base_facet (T : (P.polarBase hd h).Face) (hz : dim T = 0) :
    ∃ f, point T = P.outward f ∧ T.val = P.facetLabels f := by
  obtain ⟨i,hi⟩ := P.top_nonempty hd h T hz
  have nz : innerₗ _ (point T) ≠ 0 := by
    intro z
    have e := LinearMap.congr_fun z ((P.polarBase hd h).p i)
    rw [innerₗ_apply_apply,real_inner_comm,on_plane hi,LinearMap.zero_apply] at e
    exact one_ne_zero e
  have rank := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  rw [← P.top_directions hd h T hz,show finrank ℝ (Space d) = d by simp [Space]] at rank
  have all := h.2.2.2.2.2.2 (point T)
  rw [P.base_support hd h T i hi] at all
  obtain ⟨f,ef⟩ := all rank
  refine ⟨f,sub_eq_zero.mp (P.centered_facet_total h f _ ?_),ef.symm⟩
  intro j hj
  have hj' : j ∈ T.val := ef ▸ (show j ∈ P.facetLabels f from hj)
  rw [inner_sub_right,P.outward_eq h f j hj,sub_eq_zero]
  exact on_plane hj'

end ProjectiveRigidity.Framework
