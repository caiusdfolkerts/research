module
public import Rigidity.FaceOrder

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S T : P.Face}

/-- Directions along the interval of faces from S to T. -/
def sectionSpace (S T : P.Face) := tangent S ⊓ flat T

theorem section_rank (le : S ≤ T) :
    rank S + finrank ℝ (sectionSpace S T) = rank T :=
  Submodule.finrank_add_inf_finrank_orthogonal (flat_mono le)

theorem split_tangent (le : S ≤ T) {v : Space d} (hv : v ∈ tangent S) :
    ∃ x ∈ sectionSpace S T, ∃ y ∈ tangent T, v = x + y := by
  obtain ⟨x,hx,y,hy,eq⟩ := (flat T).exists_add_mem_mem_orthogonal v
  refine ⟨x, ⟨?_,hx⟩,y,hy,eq⟩
  rw [eq] at hv
  exact ((tangent S).add_mem_iff_left (tangent_anti le hy)).mp hv

theorem section_ext {u : Space d} (hu : u ∈ sectionSpace S T)
    (hz : ∀ i ∈ T.val, i ∉ S.val → ⟪P.p i,u⟫ = 0) : u = 0 := by
  have ht : u ∈ tangent T := by
    apply mem_tangent.mpr
    intro i hi
    by_cases h : i ∈ S.val
    · exact mem_tangent.mp hu.1 _ h
    · exact hz _ hi h
  exact inner_self_eq_zero.mp (perp hu.2 ht)

theorem normal_exists (i : Link S) :
    ∃ b ∈ sectionSpace S i.val, ⟪b,b⟫ = 1 ∧ 0 < ⟪b,point i.val - point S⟫ := by
  obtain ⟨x,hx,y,hy,e⟩ := split_tangent i.property.1 (point_sub_mem i.property.1)
  have nz : x ≠ 0 := by
    intro eq
    rw [eq, zero_add] at e
    obtain ⟨k,hk,hn⟩ := new_label i.property.lt
    have h := mem_tangent.mp hy k hk
    rw [← e, inner_sub_right, on_plane hk] at h
    exact (below hn).ne (sub_eq_zero.mp h).symm
  have pos := norm_pos_iff.mpr nz
  refine ⟨‖x‖⁻¹ • x,(sectionSpace S i.val).smul_mem _ hx,?_,?_⟩
  · rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ pos.ne', one_pow]
  · rw [e, real_inner_smul_left, inner_add_right, perp hx.2 hy, add_zero]
    exact mul_pos (inv_pos.mpr pos) (real_inner_self_pos.mpr nz)

/-- Unit outward conormal of the polar facet indexed by i. -/
def b (i : Link S) := Classical.choose (normal_exists i)

def height (i : Link S) := ⟪b i,point i.val - point S⟫

theorem b_mem (i : Link S) : b i ∈ sectionSpace S i.val := (normal_exists i).choose_spec.1
theorem b_tan (i : Link S) : b i ∈ tangent S := (b_mem i).1
theorem b_flat (i : Link S) : b i ∈ flat i.val := (b_mem i).2
theorem b_unit (i : Link S) : ⟪b i,b i⟫ = 1 := (normal_exists i).choose_spec.2.1
theorem height_pos (i : Link S) : 0 < height i := (normal_exists i).choose_spec.2.2
theorem b_ne (i : Link S) : b i ≠ 0 := by
  intro e
  have h := b_unit i
  simp [e] at h

theorem along_step (i : Link S) {v : Space d} (hv : v ∈ sectionSpace S i.val) :
    v = ⟪b i,v⟫ • b i := by
  have eq : Submodule.span ℝ {b i} = sectionSpace S i.val := by
    apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr (b_mem i)))
    rw [finrank_span_singleton (b_ne i)]
    have r := section_rank i.property.1
    rw [i.property.2] at r
    omega
  rw [← eq,Submodule.mem_span_singleton] at hv
  obtain ⟨r,rfl⟩ := hv
  rw [real_inner_smul_right,b_unit,mul_one]

theorem remove_normal (i : Link S) {v : Space d} (hv : v ∈ tangent S) :
    v - ⟪b i,v⟫ • b i ∈ tangent i.val := by
  obtain ⟨x,hx,y,hy,rfl⟩ := split_tangent i.property.1 hv
  rw [inner_add_right,perp (b_flat i) hy,add_zero,← along_step i hx,add_sub_cancel_left]
  exact hy

theorem step_tangent (i : Link S) {v : Space d} (hv : v ∈ tangent S) :
    v ∈ tangent i.val ↔ ⟪b i,v⟫ = 0 := by
  refine ⟨perp (b_flat i), fun e => ?_⟩
  simpa only [e,zero_smul,sub_zero] using remove_normal i hv

theorem height_at (i : Link S) {U : P.Face} (le : i.val ≤ U) :
    ⟪b i,point U - point S⟫ = height i := by
  have eq := perp (b_flat i) (point_sub_mem le)
  rw [inner_sub_right, sub_eq_zero] at eq
  rw [height,inner_sub_right,inner_sub_right,eq]

def slack (S : P.Face) (v : V) := 1 - ⟪P.p v,point S⟫
theorem slack_pos {v : V} (hv : v ∉ S.val) : 0 < slack S v := sub_pos.mpr (below hv)

def ratio (S : P.Face) (v : V) (x : Space d) := ⟪P.p v,x⟫ / slack S v

theorem ratio_point (S : P.Face) {v : V} (hn : v ∉ S.val) {U : P.Face} (hu : v ∈ U.val) :
    ratio S v (point U - point S) = 1 := by
  rw [ratio,inner_sub_right,on_plane hu]
  exact div_self (slack_pos hn).ne'

theorem ratio_step (i : Link S) {v : V} (hv : v ∈ i.val.val) (hn : v ∉ S.val)
    {x : Space d} (hx : x ∈ tangent S) :
    ratio S v x = ⟪b i,x⟫ / height i := by
  let c := ⟪b i,x⟫ / height i
  have ht : x - c • (point i.val - point S) ∈ tangent i.val := by
    rw [step_tangent i ((tangent S).sub_mem hx
      ((tangent S).smul_mem c (point_sub_mem i.property.1))),
      inner_sub_right,real_inner_smul_right, height_at i le_rfl]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (height_pos i).ne').symm
  have eq := mem_tangent.mp ht _ hv
  rw [inner_sub_right,real_inner_smul_right,inner_sub_right,on_plane hv,sub_eq_zero] at eq
  exact (div_eq_iff (slack_pos hn).ne').mpr eq

theorem ratio_bound (i : Link S) (v : V) (hn : v ∉ S.val) :
    ratio S v (point i.val - point S) ≤ 1 := by
  rw [ratio, div_le_one (slack_pos hn), inner_sub_right, slack]
  exact sub_le_sub (plane_le i.val v) le_rfl

theorem ratio_strict (i : Link S) (v : V) (hn : v ∉ S.val) (hi : v ∉ i.val.val) :
    ratio S v (point i.val - point S) < 1 := by
  rw [ratio, div_lt_one (slack_pos hn), inner_sub_right, slack]
  exact sub_lt_sub_right (below hi) _

theorem step_strict {i j : Link S} (ne : j ≠ i) :
    ⟪b j,point i.val - point S⟫ < height j := by
  have notle : ¬ j.val ≤ i.val := fun h =>
    ne (Subtype.ext (eq_of_rank h (by rw [i.property.2,j.property.2])))
  obtain ⟨v,hv,hn⟩ := Set.not_subset.mp notle
  have h : v ∉ S.val := fun e => hn (i.property.1 e)
  have lt := ratio_strict i v h hn
  rwa [ratio_step j hv h (point_sub_mem i.property.1), div_lt_one (height_pos j)] at lt

end ProjectiveRigidity.Polytope
