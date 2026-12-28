module
public import Rigidity.FaceAngles

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S T : P.Face}

/-- Pyramidal recursion on the polar faces. The proof uses the recursion
directly, so no regularity of a volume function is required. -/
def mass (S : P.Face) : ℝ :=
  if dim S = 0 then 1 else
    (∑ i : Link S, mass i.val * height i) / (dim S : ℝ)
termination_by dim S
decreasing_by exact dim_lt i.property.lt

theorem mass_zero (hd : dim S = 0) : mass S = 1 := by rw [mass, ite_eq_left hd]

theorem mass_pos (S : P.Face) : 0 < mass S := by
  induction S using (measure (dim (P := P))).wf.induction with
  | h S ih =>
    rw [mass]
    split_ifs with h
    · exact one_pos
    have pos := Nat.pos_of_ne_zero h
    have := link_nonempty pos
    exact div_pos (Finset.sum_pos (fun i _ =>
      mul_pos (ih i.val (dim_lt i.property.lt)) (height_pos i)) Finset.univ_nonempty)
      (by exact_mod_cast pos)

theorem mass_rec (S : P.Face) :
    (∑ i : Link S, mass i.val * height i) = (dim S : ℝ) * mass S := by
  by_cases hd : dim S = 0
  · have : IsEmpty (Link S) := ⟨no_link hd⟩
    simp [hd]
  rw [mass, ite_eq_right hd, mul_div_cancel₀ _ (by exact_mod_cast hd)]

/-- Centroid of each polar face, specified by its first moment. -/
def center (S : P.Face) : Space d :=
  (((dim S : ℝ) + 1) * mass S)⁻¹ •
    (mass S • point S + ∑ i : Link S, (mass i.val * height i) • center i.val)
termination_by dim S
decreasing_by exact dim_lt i.property.lt

theorem center_zero (hd : dim S = 0) : center S = point S := by
  have : IsEmpty (Link S) := ⟨no_link hd⟩
  rw [center]
  simp [mass_zero hd,hd]

theorem center_rec (S : P.Face) :
    (((dim S : ℝ) + 1) * mass S) • center S =
      mass S • point S + ∑ i : Link S, (mass i.val * height i) • center i.val := by
  rw [center]
  exact smul_inv_smul₀ (mul_ne_zero (by positivity) (mass_pos S).ne') _

theorem center_mem (S : P.Face) : center S - point S ∈ tangent S := by
  induction S using (measure (dim (P := P))).wf.induction with
  | h S ih =>
    apply mem_tangent.mpr
    intro v hv
    have eq (i : Link S) : ⟪P.p v,center i.val⟫ = 1 := by
      have vi : v ∈ i.val.val := i.property.1 hv
      have e := mem_tangent.mp (ih i.val (dim_lt i.property.lt)) v vi
      rwa [inner_sub_right,on_plane vi, sub_eq_zero] at e
    have h := congrArg (fun x => ⟪P.p v,x⟫) (center_rec S)
    simp only [real_inner_smul_right,inner_add_right,inner_sum,on_plane hv,eq,
      mul_one,mass_rec] at h
    rw [inner_sub_right, on_plane hv, sub_eq_zero]
    apply mul_left_cancel₀ (show ((dim S : ℝ) + 1) * mass S ≠ 0 from
      mul_ne_zero (by positivity) (mass_pos S).ne')
    rw [h]; ring

theorem center_sub_mem (le : S ≤ T) : center T - point S ∈ tangent S := by
  rw [← sub_add_sub_cancel (center T) (point T) (point S)]
  exact (tangent S).add_mem (tangent_anti le (center_mem T)) (point_sub_mem le)

def Balance (S : P.Face) : Prop := ∑ i : Link S, mass i.val • b i = 0

def Divergence (S : P.Face) : Prop :=
  ∀ u ∈ tangent S, (∑ i : Link S, (mass i.val * ⟪b i,u⟫) • center i.val) = mass S • u

theorem Balance.scalar (h : Balance S) (x : Space d) :
    ∑ i : Link S, mass i.val * ⟪b i,x⟫ = 0 := by
  simpa only [sum_inner, real_inner_smul_left,inner_zero_left] using
    congrArg (fun y => ⟪y,x⟫) (show (∑ i : Link S, mass i.val • b i) = 0 from h)

/-- The reference point in the pyramid formulas can be changed within the
affine hull once the lower face identities have been established. -/
theorem mass_at (bal : Balance S) (x : Space d) :
    ∑ i : Link S, mass i.val * ⟪b i,point i.val - x⟫ = (dim S : ℝ) * mass S := by
  have eq (i : Link S) : ⟪b i,point i.val - x⟫ = height i - ⟪b i,x - point S⟫ := by
    rw [height,inner_sub_right,inner_sub_right,inner_sub_right]; ring
  simp only [eq,mul_sub,Finset.sum_sub_distrib,mass_rec,bal.scalar,sub_zero]

theorem center_at (div : Divergence S) {x : Space d} (hx : x - point S ∈ tangent S) :
    (((dim S : ℝ)+1) * mass S) • center S =
      mass S • x + ∑ i : Link S, (mass i.val * ⟪b i,point i.val - x⟫) • center i.val := by
  have eq (i : Link S) : ⟪b i,point i.val - x⟫ = height i - ⟪b i,x - point S⟫ := by
    rw [height,inner_sub_right,inner_sub_right,inner_sub_right]; ring
  simp only [eq,mul_sub,sub_smul,Finset.sum_sub_distrib,div _ hx,smul_sub,center_rec]
  abel

end ProjectiveRigidity.Polytope
