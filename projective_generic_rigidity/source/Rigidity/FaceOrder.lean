module
public import Rigidity.System
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Sets

@[expose] public section
noncomputable section
namespace ProjectiveRigidity
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*}

/-- Centered vertices, with the origin strictly inside their convex hull. -/
structure Polytope (d : ℕ) (V : Type*) where
  p : V → Space d
  positive : ∀ x : Space d, x ≠ 0 → ∃ i, 0 < ⟪p i,x⟫
  exposed : ∀ i, ∃ x : Space d, ⟪p i,x⟫ = 1 ∧ ∀ j, j ≠ i → ⟪p j,x⟫ < 1

namespace Polytope
variable (P : Polytope d V)

theorem vertex_ne_zero (i : V) : P.p i ≠ 0 := by
  obtain ⟨x,hx,_⟩ := P.exposed i
  intro h
  simp [h] at hx

def exposes (s : Set V) (x : Space d) : Prop :=
  (∀ i ∈ s, ⟪P.p i,x⟫ = 1) ∧ ∀ i ∉ s, ⟪P.p i,x⟫ < 1

/-- Proper faces, including the empty face. The dual face is the set of
supporting forms taking the value one on these labels. -/
abbrev Face := {s : Set V // ∃ x, P.exposes s x}

def origin : P.Face := ⟨∅,0,by simp [exposes]⟩

def vertex (i : V) : P.Face := by
  refine ⟨{i},?_⟩
  obtain ⟨x,hx,h⟩ := P.exposed i
  exact ⟨x,by simpa [exposes] using And.intro hx h⟩

variable {P}

def point (S : P.Face) : Space d :=
  if S = P.origin then 0 else Classical.choose S.property

@[simp] theorem point_origin : point P.origin = 0 := by simp [point]

theorem point_spec (S : P.Face) : P.exposes S.val (point S) := by
  by_cases e : S = P.origin
  · subst S; rw [point_origin]; simp [origin, exposes]
  simp only [point, e, ↓reduceIte]
  exact Classical.choose_spec S.property

theorem on_plane {S : P.Face} {i : V} (hi : i ∈ S.val) : ⟪P.p i, point S⟫ = 1 :=
  (point_spec S).1 i hi

theorem below {S : P.Face} {i : V} (hi : i ∉ S.val) : ⟪P.p i, point S⟫ < 1 :=
  (point_spec S).2 i hi

theorem plane_le (S : P.Face) (i : V) : ⟪P.p i, point S⟫ ≤ 1 := by
  by_cases h : i ∈ S.val
  · exact (on_plane h).le
  · exact (below h).le

theorem mem_of_on {S : P.Face} {i : V} (h : ⟪P.p i, point S⟫ = 1) : i ∈ S.val :=
  by_contra fun hn => (below hn).ne h

theorem new_label {S T : P.Face} (h : S < T) : ∃ v, v ∈ T.val ∧ v ∉ S.val :=
  Set.not_subset.mp h.not_ge

def flat (S : P.Face) : Submodule ℝ (Space d) := Submodule.span ℝ (P.p '' S.val)
def tangent (S : P.Face) := (flat S)ᗮ
def rank (S : P.Face) := finrank ℝ (flat S)
def dim (S : P.Face) := finrank ℝ (tangent S)

theorem rank_dim (S : P.Face) : rank S + dim S = d := by
  rw [rank, dim, tangent, Submodule.finrank_add_finrank_orthogonal]
  simp [Space]

@[simp] theorem flat_origin : flat P.origin = ⊥ := by simp [flat,origin]
@[simp] theorem tangent_origin : tangent P.origin = ⊤ := by simp [tangent]
@[simp] theorem rank_origin : rank P.origin = 0 := by simp [rank]
@[simp] theorem dim_origin : dim P.origin = d := by simpa using rank_dim P.origin

theorem mem_flat {S : P.Face} {i : V} (hi : i ∈ S.val) : P.p i ∈ flat S :=
  Submodule.subset_span (mem_image_of_mem _ hi)

theorem flat_mono {S T : P.Face} (h : S ≤ T) : flat S ≤ flat T :=
  Submodule.span_mono (image_mono h)

theorem tangent_anti {S T : P.Face} (h : S ≤ T) : tangent T ≤ tangent S :=
  Submodule.orthogonal_le (flat_mono h)

theorem perp {S : P.Face} {u v : Space d} (hu : u ∈ flat S) (hv : v ∈ tangent S) :
    ⟪u,v⟫ = 0 := (flat S).inner_right_of_mem_orthogonal hu hv

theorem mem_tangent {S : P.Face} {u : Space d} :
    u ∈ tangent S ↔ ∀ i ∈ S.val, ⟪P.p i,u⟫ = 0 := by
  refine ⟨fun h i hi => perp (mem_flat hi) h, fun h => ?_⟩
  have le : flat S ≤ (innerₗ _ u).ker := by
    unfold flat
    rw [Submodule.span_le]
    rintro _ ⟨i,hi,rfl⟩
    exact (real_inner_comm (P.p i) u).trans (h i hi)
  exact ((flat S).mem_orthogonal' _).mpr fun _ hv => le hv

theorem point_sub_mem {S T : P.Face} (h : S ≤ T) : point T - point S ∈ tangent S := by
  apply mem_tangent.mpr
  intro i hi
  rw [inner_sub_right,on_plane hi,on_plane (show i ∈ T.val from h hi),sub_self]

theorem rank_lt {S T : P.Face} (h : S < T) : rank S < rank T := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (flat_mono h.le) ?_
  intro le
  obtain ⟨i,hi,hn⟩ := new_label h
  have z := perp (le (mem_flat hi)) (point_sub_mem h.le)
  rw [inner_sub_right,on_plane hi] at z
  exact (below hn).ne (sub_eq_zero.mp z).symm

theorem dim_lt {S T : P.Face} (h : S < T) : dim T < dim S := by
  have := rank_lt h
  have := rank_dim S
  have := rank_dim T
  omega

theorem eq_of_rank {S T : P.Face} (h : S ≤ T) (r : rank T ≤ rank S) : S = T :=
  h.eq_or_lt.resolve_right fun lt => r.not_gt (rank_lt lt)

@[simp] theorem rank_vertex (i : V) : rank (P.vertex i) = 1 := by
  change finrank ℝ (Submodule.span ℝ (P.p '' ({i} : Set V))) = 1
  rw [image_singleton, finrank_span_singleton (P.vertex_ne_zero i)]

/-- A cover in the face lattice. -/
def Step (S T : P.Face) : Prop := S ≤ T ∧ rank T = rank S + 1
abbrev Link (S : P.Face) := {T : P.Face // Step S T}

theorem Step.lt {S T : P.Face} (h : Step S T) : S < T := by
  apply lt_of_le_of_ne h.1
  intro e
  have := h.2
  rw [e] at this
  omega

theorem Step.dim_eq {S T : P.Face} (h : Step S T) : dim T + 1 = dim S := by
  have := rank_dim S
  have := rank_dim T
  have := h.2
  omega

theorem origin_le (S : P.Face) : P.origin ≤ S := empty_subset _

def vertexLink (i : V) : Link P.origin :=
  ⟨P.vertex i,origin_le _, by simp⟩

def vertexEquiv (P : Polytope d V) : V ≃ Link P.origin :=
  Equiv.ofBijective vertexLink (by
    constructor
    · intro i j h
      have eq : ({i} : Set V) = {j} := congrArg (fun x : Link P.origin => x.val.val) h
      exact singleton_eq_singleton_iff.mp eq
    · intro S
      obtain ⟨i,hi,_⟩ := new_label S.property.lt
      refine ⟨i,Subtype.ext (eq_of_rank (S := P.vertex i) (T := S.val) ?_ ?_)⟩
      · exact singleton_subset_iff.mpr hi
      · simp [S.property.2])

end Polytope
end ProjectiveRigidity
