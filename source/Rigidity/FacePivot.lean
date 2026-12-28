module
public import Rigidity.FaceDirections
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Order.Filter.Finite

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

open Filter
open scoped Topology
variable {S T : P.Face}

/-- On a one-dimensional interval, the new labels all give the same
linear functional after division by the slack. The converse follows by
testing on the orthogonal complement of the smaller face. -/
theorem step_of_equal_ratios (lt : S < T)
    (same : ∀ x ∈ tangent S, ∀ v ∈ T.val \ S.val, ∀ w ∈ T.val \ S.val,
      ratio S v x = ratio S w x) : Step S T := by
  obtain ⟨i,hi,hn⟩ := new_label lt
  obtain ⟨y,hy,z,hz,e⟩ := split_tangent lt.le (point_sub_mem lt.le)
  have pair (v : V) (hv : v ∈ T.val) : ⟪P.p v,y⟫ = slack S v := by
    have eq := congrArg (fun x => ⟪P.p v,x⟫) e
    simp only [inner_sub_right,inner_add_right, on_plane hv, mem_tangent.mp hz v hv,
      add_zero] at eq
    exact eq.symm
  have rep (x : Space d) (hx : x ∈ sectionSpace S T) : x = ratio S i x • y := by
    apply sub_eq_zero.mp
    apply section_ext ((sectionSpace S T).sub_mem hx ((sectionSpace S T).smul_mem _ hy))
    intro j hj nj
    rw [inner_sub_right, real_inner_smul_right, pair j hj,
      same x hx.1 i ⟨hi,hn⟩ j ⟨hj,nj⟩, ratio, div_mul_cancel₀ _ (slack_pos nj).ne', sub_self]
  have sp : sectionSpace S T = Submodule.span ℝ {y} := by
    apply le_antisymm _ (Submodule.span_le.mpr (singleton_subset_iff.mpr hy))
    intro x hx
    exact Submodule.mem_span_singleton.mpr ⟨_,(rep x hx).symm⟩
  have nz : y ≠ 0 := by
    intro he
    have h := pair i hi
    rw [he, inner_zero_right] at h
    exact (slack_pos hn).ne h
  have r := section_rank lt.le
  rw [sp, finrank_span_singleton nz] at r
  exact ⟨lt.le,r.symm⟩

variable [Fintype V]

/-- A sufficiently small change of the supporting form cuts out precisely
the zero set of a nonpositive functional on a face. -/
theorem face_cut (T : P.Face) (u : Space d) (le : ∀ i ∈ T.val, ⟪P.p i,u⟫ ≤ 0) :
    ∃ R : P.Face, R.val = {i ∈ T.val | ⟪P.p i,u⟫ = 0} := by
  have ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ i, i ∉ T.val →
      ⟪P.p i, point T + t • u⟫ < 1 := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ T.val
    · exact Eventually.of_forall fun _ h => (h hi).elim
    have hc : Continuous (fun t : ℝ => ⟪P.p i,point T + t • u⟫) := by fun_prop
    have h0 : ⟪P.p i,point T + (0 : ℝ) • u⟫ < 1 := by simpa using below hi
    exact (hc.continuousAt.eventually (gt_mem_nhds h0)).mono fun _ ht _ => ht
  obtain ⟨t,ht,good⟩ := (eventually_mem_nhdsWithin.and (ev.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))).exists
  refine ⟨⟨_,point T + t • u,?_⟩,rfl⟩
  constructor
  · rintro i ⟨hi,hz⟩
    rw [inner_add_right,real_inner_smul_right,on_plane hi,hz,mul_zero,add_zero]
  · intro i hn
    by_cases hi : i ∈ T.val
    · have hlt : ⟪P.p i,u⟫ < 0 := lt_of_le_of_ne (le i hi) fun e => hn ⟨hi,e⟩
      rw [inner_add_right,real_inner_smul_right,on_plane hi]
      exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht hlt)
    · exact good i hi

theorem maximizing_face (lt : S < T) {x : Space d} (hx : x ∈ tangent S) :
    ∃ R : P.Face, S < R ∧ R ≤ T ∧
      ∀ i ∈ R.val \ S.val, ∀ j ∈ T.val \ S.val, ratio S j x ≤ ratio S i x := by
  obtain ⟨i,hi,hmax⟩ := Set.exists_max_image (T.val \ S.val) (fun v => ratio S v x)
    (Set.toFinite _) (new_label lt)
  let m := ratio S i x
  let u := x - m • (point T - point S)
  have eq (j : V) (hj : j ∈ T.val) :
      ⟪P.p j,u⟫ = ⟪P.p j,x⟫ - m * slack S j := by
    unfold u
    rw [inner_sub_right,real_inner_smul_right,inner_sub_right,on_plane hj]
    rfl
  have onS (j : V) (hj : j ∈ S.val) : ⟪P.p j,u⟫ = 0 :=
    mem_tangent.mp ((tangent S).sub_mem hx
      ((tangent S).smul_mem _ (point_sub_mem lt.le))) j hj
  obtain ⟨R,hR⟩ := face_cut T u (by
    intro j hj
    by_cases h : j ∈ S.val
    · exact (onS j h).le
    rw [eq j hj,sub_nonpos]
    exact (div_le_iff₀ (slack_pos h)).mp (hmax j ⟨hj,h⟩))
  have mem (j : V) : j ∈ R.val ↔ j ∈ T.val ∧ ⟪P.p j,u⟫ = 0 := by rw [hR]; rfl
  have ir : i ∈ R.val := by
    refine (mem i).mpr ⟨hi.1,?_⟩
    rw [eq _ hi.1,sub_eq_zero]
    exact (div_mul_cancel₀ _ (slack_pos hi.2).ne').symm
  refine ⟨R,lt_of_le_not_ge (fun j hj => (mem j).mpr ⟨lt.le hj,onS j hj⟩)
    (fun h => hi.2 (h ir)), fun j hj => ((mem j).mp hj).1, ?_⟩
  intro j hj k hk
  obtain ⟨jt,jz⟩ := (mem j).mp hj.1
  rw [eq _ jt,sub_eq_zero] at jz
  exact (hmax k hk).trans ((div_eq_iff (slack_pos hj.2).ne').mpr jz).symm.le

theorem link_below (lt : S < T) : ∃ i : Link S, i.val ≤ T := by
  let A : Set P.Face := {R | S < R ∧ R ≤ T}
  obtain ⟨R,⟨sr,rt⟩,minimal⟩ := Set.exists_min_image A rank (Set.toFinite _) ⟨T,lt,le_rfl⟩
  refine ⟨⟨R,step_of_equal_ratios sr ?_⟩,rt⟩
  intro x hx v hv w hw
  obtain ⟨Q,sq,qr,best⟩ := maximizing_face sr hx
  have eq := eq_of_rank qr (minimal Q ⟨sq,qr.trans rt⟩)
  subst Q
  exact le_antisymm (best w hw v hv) (best v hv w hw)

theorem maximizing_link (lt : S < T) {x : Space d} (hx : x ∈ tangent S) :
    ∃ i : Link S, i.val ≤ T ∧
      ∀ j ∈ T.val \ S.val, ratio S j x ≤ ⟪b i,x⟫ / height i := by
  obtain ⟨R,sr,rt,best⟩ := maximizing_face lt hx
  obtain ⟨i,ir⟩ := link_below sr
  obtain ⟨v,hv,hn⟩ := new_label i.property.lt
  exact ⟨i,ir.trans rt,fun j hj =>
    (best v ⟨ir hv,hn⟩ j hj).trans_eq (ratio_step i hv hn hx)⟩

end ProjectiveRigidity.Polytope
