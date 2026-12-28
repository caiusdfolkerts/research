module
public import Rigidity.FacePivot

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S T : P.Face}

theorem distinct_normals {i j : Link S} (e : b i = b j) : i = j := by
  by_contra ne
  have hj := step_strict ne
  have hi := step_strict (Ne.symm ne)
  rw [e] at hj
  rw [← e] at hi
  exact lt_asymm hj hi

variable [Fintype V]

/-- Moving a polar support point along a tangent ray, take the first
vertex inequality that becomes tight. A cover contained in the resulting
face gives a maximizing conormal. -/
theorem first_contact {u : Space d} (hu : u ∈ tangent S) (nz : u ≠ 0) :
    ∃ i : Link S, 0 < ⟪b i,u⟫ ∧
      ∀ v ∉ S.val, ratio S v u ≤ ⟪b i,u⟫ / height i := by
  obtain ⟨v,hv⟩ := P.positive u nz
  have hn : v ∉ S.val := fun h => hv.ne' (mem_tangent.mp hu v h)
  obtain ⟨j,hj,best⟩ := Set.exists_max_image (S.valᶜ) (fun k => ratio S k u)
    (Set.toFinite _) ⟨v,hn⟩
  let m := ratio S j u
  have pos : 0 < m := (div_pos hv (slack_pos hn)).trans_le (best v hn)
  let y := point S + m⁻¹ • u
  have on_ (k : V) (hk : k ∈ S.val) : ⟪P.p k,y⟫ = 1 := by
    unfold y
    rw [inner_add_right,real_inner_smul_right,mem_tangent.mp hu k hk,mul_zero,
      add_zero,on_plane hk]
  have eval (k : V) : ⟪P.p k,y⟫ = ⟪P.p k,point S⟫ + ⟪P.p k,u⟫ / m := by
    unfold y
    rw [inner_add_right,real_inner_smul_right,div_eq_inv_mul]
  have eq (k : V) (hk : k ∉ S.val) : ⟪P.p k,y⟫ = 1 ↔ ratio S k u = m := by
    rw [eval, add_comm, ← eq_sub_iff_add_eq, div_eq_iff pos.ne', ratio, div_eq_iff (slack_pos hk).ne']
    simp [slack,mul_comm]
  have le (k : V) : ⟪P.p k,y⟫ ≤ 1 := by
    by_cases hk : k ∈ S.val
    · exact (on_ k hk).le
    rw [eval,add_comm,← le_sub_iff_add_le,div_le_iff₀ pos,mul_comm]
    exact (div_le_iff₀ (slack_pos hk)).mp (best k hk)
  let T : P.Face := ⟨{k | ⟪P.p k,y⟫ = 1},y,fun _ e => e,
    fun k he => lt_of_le_of_ne (le k) he⟩
  have st : S < T := lt_of_le_not_ge (fun k hk => on_ k hk)
    (fun h => hj (h ((eq j hj).mpr rfl)))
  obtain ⟨i,hi⟩ := link_below st
  obtain ⟨k,hk,hks⟩ := new_label i.property.lt
  have value : ⟪b i,u⟫ / height i = m :=
    (ratio_step i hk hks hu).symm.trans ((eq k hks).mp (hi hk))
  refine ⟨i, ?_, fun l hl => (best l hl).trans_eq value.symm⟩
  rw [(div_eq_iff (height_pos i).ne').mp value]
  exact mul_pos pos (height_pos i)

theorem link_total {x : Space d} (hx : x ∈ tangent S)
    (zero : ∀ i : Link S, ⟪b i,x⟫ = 0) : x = 0 := by
  by_contra ne
  obtain ⟨i,hi,_⟩ := first_contact hx ne
  exact hi.ne' (zero i)

theorem link_nonempty (hd : 0 < dim S) : Nonempty (Link S) := by
  obtain ⟨x,hx,nz⟩ := (tangent S).exists_mem_ne_zero_of_ne_bot
    (by intro e; rw [dim,e,finrank_bot] at hd; exact lt_irrefl _ hd)
  exact ⟨(first_contact hx nz).choose⟩

omit [Fintype V] in
theorem no_link (hd : dim S = 0) (i : Link S) : False := by
  have := i.property.dim_eq
  omega

theorem interval_total (st : S ≤ T) {x : Space d} (hx : x ∈ tangent S)
    (zero : ∀ i : Link S, i.val ≤ T → ⟪b i,x⟫ = 0) : x ∈ tangent T := by
  rcases st.eq_or_lt with rfl | lt
  · exact hx
  obtain ⟨i,hi,top⟩ := maximizing_link lt hx
  obtain ⟨j,hj,bot⟩ := maximizing_link lt ((tangent S).neg_mem hx)
  apply mem_tangent.mpr
  intro k hk
  by_cases h : k ∈ S.val
  · exact mem_tangent.mp hx k h
  have upper := top k ⟨hk,h⟩
  have lower := bot k ⟨hk,h⟩
  rw [zero i hi,zero_div,ratio,div_le_iff₀ (slack_pos h),zero_mul] at upper
  rw [inner_neg_right,zero j hj,neg_zero,zero_div,ratio,inner_neg_right,
    div_le_iff₀ (slack_pos h),zero_mul,neg_nonpos] at lower
  exact le_antisymm upper lower

theorem section_total (st : S ≤ T) {x : Space d} (hx : x ∈ sectionSpace S T)
    (zero : ∀ i : Link S, i.val ≤ T → ⟪b i,x⟫ = 0) : x = 0 :=
  inner_self_eq_zero.mp (perp hx.2 (interval_total st hx.1 zero))

omit [Fintype V] in
/-- The polar interval in dimension one has exactly the two opposite
unit conormals. -/
theorem one_dim_normals (hd : dim S = 1) (i j : Link S) (ne : j ≠ i) :
    b j = -b i := by
  have sub : tangent S = sectionSpace S i.val := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq inf_le_left
    have r := section_rank i.property.1
    rw [i.property.2] at r
    change finrank ℝ (sectionSpace S i.val) = dim S
    omega
  have e := along_step i (v := b j) (sub ▸ b_tan j)
  let c := ⟪b i,b j⟫
  have sq : c * c = 1 := by
    have eq := b_unit j
    rw [e, real_inner_smul_left, real_inner_smul_right, b_unit, mul_one] at eq
    exact eq
  have cn : c ≠ 1 := fun hc => ne (distinct_normals (by rw [e, show ⟪b i,b j⟫ = 1 from hc,one_smul]))
  have cm : c = -1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (c - 1) * (c - -1) = 0 by nlinarith)).resolve_left
    exact sub_ne_zero.mpr cn
  rw [e,show ⟪b i,b j⟫ = -1 from cm,neg_one_smul]

theorem opposite_exists (i : Link S) : ∃ j : Link S, j ≠ i := by
  obtain ⟨j,hj,_⟩ := first_contact ((tangent S).neg_mem (b_tan i)) (neg_ne_zero.mpr (b_ne i))
  refine ⟨j,fun e => ?_⟩
  rw [e,inner_neg_right,b_unit] at hj
  norm_num at hj

end ProjectiveRigidity.Polytope
