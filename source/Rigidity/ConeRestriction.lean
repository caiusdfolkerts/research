module
public import Rigidity.MomentData

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

def vectorCut (i : Link S) (X : Link S → Space d) (U : Link i.val) : Space d :=
  (sine i U)⁻¹ • (X (other i U) - cosine i U • X i)

theorem vectorCut_pair (i : Link S) (X : Link S → Space d) (U : Link i.val) (v : Space d) :
    ⟪v,vectorCut i X U⟫ = cut i (fun j => ⟪v,X j⟫) U := by
  rw [vectorCut,real_inner_smul_right,inner_sub_right,real_inner_smul_right,cut,div_eq_inv_mul]

structure Tangential (X : Link S → Space d) : Prop where
  mem : ∀ i, X i ∈ tangent S
  radial : ∀ i, ⟪b i,X i⟫ = 0
  bars : ∀ (i : Link S) (U : Link i.val),
    ⟪b i,X (other i U)⟫ = -⟪b (other i U),X i⟫

theorem scaled_tangential (u : Link S → Space d) (hu : ConeField site u Adj)
    (ht : ∀ i, u i ∈ tangent S) : Tangential (fun i => height i • u i) where
  mem i := (tangent S).smul_mem _ (ht i)
  radial i := by rw [real_inner_smul_right,← height_pair,hu.2,mul_zero,mul_zero]
  bars i U := by
    have e := hu.1 i (other i U) ⟨U,rfl⟩
    rw [inner_sub_left,inner_sub_right,inner_sub_right,hu.2,hu.2] at e
    rw [real_inner_smul_right,real_inner_smul_right,← height_pair,← height_pair,
      show ⟪site i,u (other i U)⟫ = -⟪site (other i U),u i⟫ by linarith]
    ring

variable {X : Link S → Space d}

theorem Tangential.reverse (h : Tangential X) (i : Link S) (U : Link i.val) :
    ⟪b (back i U),X (other i U)⟫ = -⟪b U,X i⟫ := by
  rw [pair_back,pair_upper i U,h.radial,h.radial,h.bars]
  ring

def corrected (i : Link S) (X : Link S → Space d) (U : Link i.val) :=
  vectorCut i X U + ⟪b U,X i⟫ • b i

theorem Tangential.corrected_mem (h : Tangential X) (i : Link S) (U : Link i.val) :
    corrected i X U ∈ tangent U.val := by
  have ht : corrected i X U ∈ tangent S :=
    (tangent S).add_mem ((tangent S).smul_mem _
      ((tangent S).sub_mem (h.mem _) ((tangent S).smul_mem _ (h.mem _))))
      ((tangent S).smul_mem _ (b_tan i))
  have hi : ⟪b i,corrected i X U⟫ = 0 := by
    rw [corrected,inner_add_right,real_inner_smul_right,b_unit,vectorCut_pair,cut,
      pair_upper i U,h.radial,h.bars]
    ring
  apply (step_tangent U ((step_tangent i ht).mpr hi)).mpr
  rw [pair_upper i U,hi,mul_zero,sub_zero]
  rw [div_eq_zero_iff]
  left
  rw [corrected,inner_add_right,real_inner_smul_right,real_inner_comm (b i),
    vectorCut_pair,cut,pair_upper i U,h.radial,h.radial]
  change _ + _ * cosine i U = 0
  ring

theorem corrected_pair (i : Link S) (X : Link S → Space d)
    (U : Link i.val) (W : Link U.val) :
    ⟪b W,corrected i X U⟫ = ⟪b W,vectorCut i X U⟫ := by
  rw [corrected,inner_add_right,real_inner_smul_right,real_inner_comm (b i),
    perp (flat_mono U.property.1 (b_flat i)) (b_tan W),mul_zero,add_zero]

theorem corrected_sum (i : Link S) (X : Link S → Space d) :
    (∑ U : Link i.val, mass U.val • corrected i X U) =
      ∑ U : Link i.val, mass U.val • vectorCut i X U := by
  simp only [corrected,smul_add,smul_smul,Finset.sum_add_distrib,← Finset.sum_smul,
    (balance i.val).scalar,zero_smul,add_zero]

theorem M_vector (i : Link S) (u : Link S → Space d) :
    stressAction (M mass) u i =
      height i • ∑ U : Link i.val, mass U.val • corrected i (fun j => height j • u j) U := by
  rw [corrected_sum]
  apply ext_inner_right ℝ
  intro x
  rw [M_pair,real_inner_smul_left,sum_inner,form,mul_comm,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [real_inner_smul_left,real_inner_comm x,vectorCut_pair]
  simp only [real_inner_comm x]

theorem Tangential.moment (h : Tangential X) (i : Link S) (U : Link i.val)
    (x : Space d) (β : ℝ) :
    ⟪mass U.val • corrected i X U,x⟫ =
      ∑ W : Link U.val, mass W.val * ⟪b W,vectorCut i X U⟫ *
        (⟪center W.val - point S,x⟫ - β) := by
  have e := congrArg (fun y => ⟪y,x⟫) (divergence U.val _ (h.corrected_mem i U))
  simp only [sum_inner,real_inner_smul_left,corrected_pair] at e
  rw [real_inner_smul_left,← e]
  simp only [inner_sub_left,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    (balance U.val).scalar,zero_mul,sub_zero]

end ProjectiveRigidity.Polytope
