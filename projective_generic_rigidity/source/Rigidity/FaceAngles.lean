module
public import Rigidity.FaceDiamond

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face} (i : Link S) (U : Link i.val)

def cosine := ⟪b i,b (other i U)⟫
def sine := ⟪b U,b (other i U)⟫

theorem sine_pos : 0 < sine i U := other_positive i U (other_le i U) (other_ne i U)

theorem b_other : b (other i U) = cosine i U • b i + sine i U • b U :=
  expand_two i U ⟨b_tan _,flat_mono (other_le i U) (b_flat _)⟩

theorem sine_cosine : cosine i U ^ 2 + sine i U ^ 2 = 1 := by
  have eq := b_unit (other i U)
  conv_lhs at eq => lhs; rw [b_other]
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left] at eq
  simpa only [cosine,sine,pow_two] using eq

@[simp] theorem cosine_back : cosine (other i U) (back i U) = cosine i U := by
  rw [cosine,other_back,real_inner_comm]
  rfl

@[simp] theorem sine_back : sine (other i U) (back i U) = sine i U := by
  have eq := sine_cosine (other i U) (back i U)
  rw [cosine_back] at eq
  nlinarith [sine_cosine i U,sine_pos i U,sine_pos (other i U) (back i U)]

theorem pair_other (x : Space d) :
    ⟪b (other i U),x⟫ = cosine i U * ⟪b i,x⟫ + sine i U * ⟪b U,x⟫ := by
  rw [b_other,inner_add_left,real_inner_smul_left,real_inner_smul_left]

theorem pair_upper (x : Space d) :
    ⟪b U,x⟫ = (⟪b (other i U),x⟫ - cosine i U * ⟪b i,x⟫) / sine i U := by
  rw [eq_div_iff (sine_pos i U).ne',pair_other]
  ring

theorem pair_back (x : Space d) :
    ⟪b (back i U),x⟫ = (⟪b i,x⟫ - cosine i U * ⟪b (other i U),x⟫) / sine i U := by
  rw [pair_upper (other i U) (back i U), other_back, cosine_back, sine_back]

theorem upper_height {T : P.Face} (le : U.val ≤ T) :
    ⟪b U,point T - point S⟫ =
      (height (other i U) - cosine i U * height i) / sine i U := by
  rw [pair_upper, height_at _ ((other_le i U).trans le), height_at i (U.property.1.trans le)]

/-- Reversing a rank-two flag reverses its oriented orthonormal frame. -/
theorem wedge_swap (x y : Space d) :
    ⟪b i,x⟫ * ⟪b U,y⟫ - ⟪b i,y⟫ * ⟪b U,x⟫ =
      -(⟪b (other i U),x⟫ * ⟪b (back i U),y⟫ -
        ⟪b (other i U),y⟫ * ⟪b (back i U),x⟫) := by
  rw [pair_upper i U x,pair_upper i U y,pair_back i U x,pair_back i U y]
  ring

theorem wedge_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : P.Face) (x y : P.Face → Space d) (v : P.Face → E) :
    (∑ i : Link S, ∑ U : Link i.val,
      (⟪b i,x U.val⟫ * ⟪b U,y U.val⟫) • v U.val) =
    ∑ i : Link S, ∑ U : Link i.val,
      (⟪b i,y U.val⟫ * ⟪b U,x U.val⟫) • v U.val := by
  let f (i : Link S) (U : Link i.val) :=
    (⟪b i,x U.val⟫ * ⟪b U,y U.val⟫ - ⟪b i,y U.val⟫ * ⟪b U,x U.val⟫) • v U.val
  have neg (i : Link S) (U : Link i.val) : f (other i U) (back i U) = -f i U := by
    unfold f
    rw [wedge_swap i U, neg_smul, neg_neg]
    rfl
  have eq := sum_reverse S f
  simp only [neg, Finset.sum_neg_distrib] at eq
  have zero : ∑ i : Link S, ∑ U : Link i.val, f i U = 0 := by
    have e := neg_eq_iff_add_eq_zero.mp eq
    have sm : (2 : ℝ) • (∑ i : Link S, ∑ U : Link i.val, f i U) = 0 := by
      rwa [two_smul]
    exact (smul_eq_zero.mp sm).resolve_left two_ne_zero
  simpa only [f,sub_smul,Finset.sum_sub_distrib,sub_eq_zero] using zero

theorem wedge_scalar (S : P.Face) (x y : P.Face → Space d) (v : P.Face → ℝ) :
    (∑ i : Link S, ∑ U : Link i.val,
      v U.val * ⟪b i,x U.val⟫ * ⟪b U,y U.val⟫) =
    ∑ i : Link S, ∑ U : Link i.val,
      v U.val * ⟪b i,y U.val⟫ * ⟪b U,x U.val⟫ := by
  simpa only [smul_eq_mul,mul_assoc,mul_left_comm,mul_comm] using wedge_sum S x y v

theorem link_star_total (i : Link S) {x : Space d} (hx : x ∈ tangent S)
    (hi : ⟪b i,x⟫ = 0) (hn : ∀ U : Link i.val, ⟪b (other i U),x⟫ = 0) : x = 0 := by
  apply link_total ((step_tangent i hx).mpr hi)
  intro U
  rw [pair_upper,hn,hi,mul_zero,sub_zero,zero_div]

end ProjectiveRigidity.Polytope
