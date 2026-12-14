module
public import Rigidity.PolygonBasics

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polygon
open Module
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {I : Type*} {J : I → Type*} [Fintype I] [∀ i, Fintype (J i)]
    {G : StressGraph I J} {z : I → Space d} (P : Polygon G z)
include P

/-- A linear functional cutting the plane along the line through r. -/
theorem line (r : I) :
    ∃ v : Space d, ⟪z r,v⟫ = 0 ∧ ∀ (i j : I) (s t : ℝ),
      s * ⟪z i,v⟫ + t * ⟪z j,v⟫ = 0 → ∃ c : ℝ, s • z i + t • z j = c • z r := by
  obtain ⟨L,dim,mem⟩ := P.planar
  obtain ⟨u,_,_,_⟩ := P.degree r
  obtain ⟨a,ha⟩ := P.vertex r
  obtain ⟨b,hb⟩ := P.edge r u
  let v := b - a
  have zero : ⟪z r,v⟫ = 0 := by rw [show v = b - a from rfl,inner_sub_right,hb.1,ha.1,sub_self]
  have pos : 0 < ⟪z (G.dst r u),v⟫ := by
    unfold v
    rw [inner_sub_right,hb.2.1]
    exact sub_pos.mpr (ha.2.2 _ (P.distinct r u) (P.distinct r u))
  let p : L := ⟨z r,mem r⟩
  let f : Dual ℝ L := (innerₗ _ v).comp L.subtype
  have fe (x : L) : f x = ⟪x.val,v⟫ := real_inner_comm x.val v
  have nz : f ≠ 0 := by
    intro h
    have e := fe ⟨z (G.dst r u),mem _⟩
    rw [h,LinearMap.zero_apply] at e
    exact pos.ne e
  have hp : p ≠ 0 := by
    intro h
    have e : z r = 0 := congrArg Subtype.val h
    have eq := ha.1
    rw [e,inner_zero_left] at eq
    exact zero_ne_one eq
  have rank := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  have le : Submodule.span ℝ ({p} : Set L) ≤ f.ker := by
    rw [Submodule.span_le,Set.singleton_subset_iff]
    change f p = 0
    rw [fe]
    exact zero
  have eq : Submodule.span ℝ ({p} : Set L) = f.ker := by
    apply Submodule.eq_of_le_of_finrank_eq le
    have low := Submodule.finrank_mono le
    rw [finrank_span_singleton hp] at low ⊢
    omega
  refine ⟨v,zero,fun i j s t hz => ?_⟩
  let x : L := ⟨s • z i + t • z j,L.add_mem (L.smul_mem _ (mem _)) (L.smul_mem _ (mem _))⟩
  have hx : x ∈ f.ker := by
    rw [LinearMap.mem_ker,fe]
    change ⟪s • z i + t • z j,v⟫ = 0
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hz]
  rw [← eq,Submodule.mem_span_singleton] at hx
  obtain ⟨c,hc⟩ := hx
  exact ⟨c,congrArg Subtype.val hc.symm⟩

end ProjectiveRigidity.Polygon
