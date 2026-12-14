module
public import Rigidity.LinkGraph

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

theorem graph_polygon (hd : dim S = 2) : Polygon (graph hd.ge) site where
  degree i := by
    have e : dim i.val = 1 := by have := i.property.dim_eq; omega
    obtain ⟨U⟩ := link_nonempty (show 0 < dim i.val by omega)
    obtain ⟨V,ne⟩ := opposite_exists U
    refine ⟨U,V,ne.symm,?_⟩
    rw [one_dim_pair e U V ne]
    ext; simp
  distinct i u := other_ne i u
  reverse i u := ⟨back i u,other_back i u⟩
  vertex i := ⟨_,site_vertex_support i⟩
  edge i u := ⟨_,site_edge_support i u⟩
  planar := ⟨tangent S,hd.le,fun i => (tangent S).smul_mem _ (b_tan i)⟩
  equilibrium := graph_equilibrium hd.ge

/-- Two-dimensional base of the signature induction. -/
theorem signature_two (hd : dim S = 2) : Signature S := by
  have := link_nonempty (show 0 < dim S by omega)
  exact signature_of_graph hd.ge (graph_polygon hd).nonpositive (graph_polygon hd).kernel

end ProjectiveRigidity.Polytope
