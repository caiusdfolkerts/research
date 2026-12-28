module
public import Rigidity.SectionFlags

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face} {W : Third S}

def tip (W : Third S) := point W.val - point S

theorem node_site (i : Node W) : site i.val ∈ sectionSpace S W.val :=
  (sectionSpace S W.val).smul_mem _ ⟨b_tan i.val,flat_mono i.property (b_flat i.val)⟩

theorem peak_mem {i : Node W} (e : Side i) : b (peak e) ∈ sectionSpace S W.val :=
  ⟨tangent_anti (i.val.property.1.trans e.val.property.1) (b_tan _),b_flat (peak e)⟩

theorem peak_orth {i : Node W} (e : Side i) :
    ⟪b i.val,b (peak e)⟫ = 0 :=
  perp (flat_mono e.val.property.1 (b_flat i.val)) (b_tan _)

theorem peak_pos {i : Node W} (e : Side i) (j : Node W) (hn : ¬ j.val.val ≤ e.val.val) :
    0 < ⟪site j.val,b (peak e)⟫ := by
  obtain ⟨v,hv,he⟩ := Set.not_subset.mp hn
  have ep := ratio_step (peak e) (j.property hv) he (b_tan (peak e))
  rw [b_unit,ratio] at ep
  have h := (div_eq_iff (slack_pos he).ne').mp ep
  have nz : v ∉ S.val := fun a => he (e.val.property.1 (i.val.property.1 a))
  rw [site_pair,← ratio_step j.val hv nz (peak_mem e).1,ratio,h]
  exact div_pos (mul_pos (one_div_pos.mpr (height_pos _)) (slack_pos he)) (slack_pos nz)

theorem peak_nn {i : Node W} (e : Side i) (j : Node W) :
    0 ≤ ⟪site j.val,b (peak e)⟫ := by
  by_cases le : j.val.val ≤ e.val.val
  · rw [site_pair,perp (flat_mono le (b_flat _)) (b_tan (peak e)),zero_div]
  exact (peak_pos e j le).le

variable [Fintype V]

theorem outside_edge {i : Node W} (e : Side i) :
    ∃ j : Node W, ¬ j.val.val ≤ e.val.val := by
  by_contra! h
  apply b_ne (peak e)
  apply section_total W.property.1 (peak_mem e)
  intro j hj
  exact perp (flat_mono (h ⟨j,hj⟩) (b_flat j)) (b_tan (peak e))

/-- The arithmetic mean of the vertices of the two-dimensional section. -/
def mid (W : Third S) :=
  (Fintype.card (Node W) : ℝ)⁻¹ • ∑ i : Node W, site i.val

def relative (i : Node W) := site i.val - mid W
def delta {i : Node W} (e : Side i) := ⟪mid W,b (peak e)⟫

theorem node_count (W : Third S) : 0 < (Fintype.card (Node W) : ℝ) := by
  have := node_nonempty W
  exact_mod_cast Fintype.card_pos

theorem delta_pos {i : Node W} (e : Side i) : 0 < delta e := by
  obtain ⟨j,hj⟩ := outside_edge e
  rw [delta,mid,real_inner_smul_left,sum_inner]
  exact mul_pos (inv_pos.mpr (node_count W))
    (Finset.sum_pos' (fun k _ => peak_nn e k) ⟨j,Finset.mem_univ _,peak_pos e j hj⟩)

theorem mid_mem (W : Third S) : mid W ∈ sectionSpace S W.val :=
  (sectionSpace S W.val).smul_mem _ (Submodule.sum_mem _ (fun i _ => node_site i))

omit [Fintype V] in
theorem site_tip (i : Node W) : ⟪site i.val,tip W⟫ = 1 := site_on i.val i.property

theorem mid_tip (W : Third S) : ⟪mid W,tip W⟫ = 1 := by
  rw [mid,real_inner_smul_left,sum_inner]
  simp only [site_tip,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    inv_mul_cancel₀ (node_count W).ne']

theorem relative_tip (i : Node W) : ⟪relative i,tip W⟫ = 0 := by
  rw [relative,inner_sub_left,site_tip,mid_tip,sub_self]

theorem mid_below (a : Space d) (le : ∀ i : Node W, ⟪site i.val,a⟫ ≤ 1)
    (lt : ∃ i : Node W, ⟪site i.val,a⟫ < 1) : ⟪mid W,a⟫ < 1 := by
  obtain ⟨j,hj⟩ := lt
  rw [mid,real_inner_smul_left,sum_inner,← div_eq_inv_mul,div_lt_one (node_count W)]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
    Finset.sum_lt_sum (s := Finset.univ) (fun k _ => le k) ⟨j,Finset.mem_univ _,hj⟩

theorem relative_support (i j : Node W) (a : Space d) (ha : Supports site i.val j.val a)
    (hk : ∃ k : Node W, k ≠ i ∧ k ≠ j) : ∃ t, Supports relative i j t := by
  obtain ⟨k,hi,hj⟩ := hk
  have lt := mid_below (W := W) a (fun m => ha.le m.val)
    ⟨k,ha.2.2 _ (fun e => hi (Subtype.ext e)) (fun e => hj (Subtype.ext e))⟩
  let t := (1 - ⟪mid W,a⟫)⁻¹ • a
  have eq (m : Node W) : ⟪relative m,t⟫ =
      (⟪site m.val,a⟫ - ⟪mid W,a⟫) / (1 - ⟪mid W,a⟫) := by
    unfold relative t
    rw [real_inner_smul_right,inner_sub_left,div_eq_inv_mul]
  have pos := sub_pos.mpr lt
  refine ⟨t,?_,?_,fun m mi mj => ?_⟩
  · rw [eq,ha.1,div_self pos.ne']
  · rw [eq,ha.2.1,div_self pos.ne']
  · rw [eq,div_lt_one pos,sub_lt_sub_iff_right]
    exact ha.2.2 _ (fun e => mi (Subtype.ext e)) (fun e => mj (Subtype.ext e))


theorem relative_vertex (i : Node W) : ∃ t, Supports relative i i t := by
  obtain ⟨e⟩ := side_nonempty i
  exact relative_support _ _ _ (site_vertex_support i.val)
    ⟨across i e,across_ne i e,across_ne i e⟩

theorem relative_edge (i : Node W) (e : Side i) :
    ∃ t, Supports relative i (across i e) t := by
  obtain ⟨k,hk⟩ := outside_edge e
  refine relative_support i (across i e) _ (site_edge_support i.val e.val) ?_
  refine ⟨k,fun h => hk ?_,fun h => hk ?_⟩
  · rw [h]; exact e.val.property.1
  · rw [h]; exact other_le i.val e.val

theorem relative_plane (W : Third S) :
    ∃ L : Submodule ℝ (Space d), finrank ℝ L ≤ 2 ∧ ∀ i : Node W, relative i ∈ L := by
  let L := sectionSpace S W.val
  let f : Dual ℝ L := (innerₗ _ (tip W)).comp L.subtype
  have fe (x : L) : f x = ⟪x.val,tip W⟫ := real_inner_comm x.val (tip W)
  have nz : f ≠ 0 := by
    intro h
    have e := fe ⟨mid W,mid_mem W⟩
    rw [h,LinearMap.zero_apply] at e
    exact zero_ne_one (e.trans (mid_tip W))
  have rk := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  have dim3 : finrank ℝ L = 3 :=
    Nat.add_left_cancel ((section_rank W.property.1).trans W.property.2)
  refine ⟨f.ker.map L.subtype,?_,fun i => ?_⟩
  · exact (Submodule.finrank_map_le _ _).trans (by omega)
  · let r : L := ⟨relative i,L.sub_mem (node_site i) (mid_mem W)⟩
    refine ⟨r,?_,rfl⟩
    change f r = 0
    rw [fe]
    exact relative_tip i

end ProjectiveRigidity.Polytope
