module
public import Rigidity.CenteredFramework
public import Rigidity.AngularWork

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Framework
open Module Set Polytope
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V F : Type*} [Fintype V] (P : Framework d V F)

omit [Fintype V] in
theorem has_vertices (h : P.ConvexRealization) : Nonempty V := by
  by_contra! empty
  have e : range P.p = ∅ := by simpa using empty
  exact bot_ne_top ((affineSpan_eq_bot ℝ).mpr e |>.symm.trans h.2.1)

theorem centered_total (h : P.ConvexRealization) (x : Space d)
    (hx : ∀ i, ⟪P.centered i,x⟫ = 0) : x = 0 := by
  have all (y : Space d) : ⟪y - P.centroid,x⟫ = 0 := by
    have mem : y ∈ affineSpan ℝ (range P.p) := by simp [h.2.1]
    refine affineSpan_induction mem ?_ ?_
    · rintro _ ⟨i,rfl⟩
      exact hx i
    · intro c u v w hu hv hw
      rw [inner_sub_left,sub_eq_zero] at hu hv hw
      rw [vsub_eq_sub,vadd_eq_add,inner_sub_left,inner_add_left,real_inner_smul_left,
        inner_sub_left,hu,hv,hw,sub_self,mul_zero,zero_add,sub_self]
  simpa only [add_sub_cancel_right,inner_self_eq_zero] using all (x + P.centroid)

theorem centered_sum (h : P.ConvexRealization) : ∑ i, P.centered i = 0 := by
  have := P.has_vertices h
  have pos : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [centered,centroid,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ pos,sub_self]

theorem centered_positive (h : P.ConvexRealization) (x : Space d) (ne : x ≠ 0) :
    ∃ i, 0 < ⟪P.centered i,x⟫ := by
  by_contra! nonpos
  apply ne
  apply P.centered_total h
  intro i
  apply (nonpos i).antisymm
  by_contra! neg
  have e := Finset.sum_lt_sum (s := Finset.univ)
    (fun j _ => nonpos j) ⟨i,Finset.mem_univ _,neg⟩
  rw [← sum_inner,P.centered_sum h,inner_zero_left,Finset.sum_const_zero] at e
  exact lt_irrefl _ e

theorem centered_exposed (hd : 0 < d) (h : P.ConvexRealization) (i : V) :
    ∃ x : Space d, ⟪P.centered i,x⟫ = 1 ∧ ∀ j, j ≠ i → ⟪P.centered j,x⟫ < 1 := by
  obtain ⟨n,hn⟩ := h.2.2.1 i
  have hi : i ∈ P.supportVertices n := by simp [hn]
  have strict (j : V) (ne : j ≠ i) : ⟪P.centered j,n⟫ < ⟪P.centered i,n⟫ := by
    have lt : ⟪n,P.p j⟫ < ⟪n,P.p i⟫ := by
      refine lt_of_le_of_ne (hi j) fun eq => ne ?_
      have hj : j ∈ P.supportVertices n := fun k => (hi k).trans eq.ge
      simpa only [hn,mem_singleton_iff] using hj
    rw [real_inner_comm n,real_inner_comm n,centered,centered,inner_sub_right,inner_sub_right]
    exact sub_lt_sub_right lt _
  have nz : n ≠ 0 := by
    intro e
    have all (j : V) : j = i := by
      by_contra ne
      have lt := strict j ne
      simp [e] at lt
    have full : vectorSpan ℝ (range P.p) = ⊤ := by
      rw [← direction_affineSpan,h.2.1,AffineSubspace.direction_top]
    have eq : P.p = fun _ => P.p i := funext fun j => congrArg P.p (all j)
    have : Nonempty V := ⟨i⟩
    rw [eq,range_const,vectorSpan_singleton] at full
    have := congrArg (fun s : Submodule ℝ (Space d) => finrank ℝ s) full
    simp [Space] at this
    omega
  obtain ⟨j,hj⟩ := P.centered_positive h n nz
  have pos : 0 < ⟪P.centered i,n⟫ := by
    rcases eq_or_ne j i with rfl | ne
    · exact hj
    exact hj.trans (strict j ne)
  refine ⟨⟪P.centered i,n⟫⁻¹ • n,?_,fun j ne => ?_⟩
  · rw [real_inner_smul_right,inv_mul_cancel₀ pos.ne']
  · rw [real_inner_smul_right,← div_eq_inv_mul,div_lt_one pos]
    exact strict j ne

def polarBase (hd : 0 < d) (h : P.ConvexRealization) : Polytope d V where
  p := P.centered
  positive := P.centered_positive h
  exposed := P.centered_exposed hd h

theorem base_support (hd : 0 < d) (h : P.ConvexRealization)
    (T : (P.polarBase hd h).Face) (i : V) (hi : i ∈ T.val) :
    P.supportVertices (point T) = T.val := by
  have eq (j : V) : ⟪point T,P.p j⟫ = ⟪(P.polarBase hd h).p j,point T⟫ + ⟪P.centroid,point T⟫ := by
    change _ = ⟪P.p j - P.centroid,point T⟫ + _
    rw [inner_sub_left,sub_add_cancel,real_inner_comm]
  ext j
  constructor
  · intro hj
    apply mem_of_on
    have le := hj i
    rw [eq,eq,on_plane hi,add_le_add_iff_right] at le
    exact (plane_le T j).antisymm le
  · intro hj k
    rw [eq,eq,on_plane hj,add_le_add_iff_right]
    exact plane_le T k

end ProjectiveRigidity.Framework
