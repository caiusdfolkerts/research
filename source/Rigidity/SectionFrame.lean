module
public import Rigidity.SectionCenter

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face} {W : Third S}

variable (i : Node W) (e : Side i)

theorem three_frame {x : Space d} (hx : x ∈ sectionSpace S W.val) :
    x = ⟪b i.val,x⟫ • b i.val + ⟪b e.val,x⟫ • b e.val + ⟪b (peak e),x⟫ • b (peak e) := by
  have mem : x - ⟪b i.val,x⟫ • b i.val ∈ sectionSpace i.val.val W.val :=
    ⟨remove_normal i.val hx.1,(flat W.val).sub_mem hx.2
      ((flat W.val).smul_mem _ (flat_mono i.property (b_flat i.val)))⟩
  have eu : ⟪b e.val,b i.val⟫ = 0 := by rw [real_inner_comm,upper_orth]
  have ew : ⟪b (peak e),b i.val⟫ = 0 := by rw [real_inner_comm,peak_orth e]
  have eq := expand_two e.val (peak e) mem
  rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    eu,ew,mul_zero,sub_zero,sub_zero] at eq
  rw [add_assoc,← eq,add_sub_cancel]

variable [Fintype V]

theorem mid_frame (x : Space d) :
    ⟪mid W,x⟫ = ⟪b i.val,mid W⟫ * ⟪b i.val,x⟫ +
      ⟪b e.val,mid W⟫ * ⟪b e.val,x⟫ + delta e * ⟪b (peak e),x⟫ := by
  conv_lhs => lhs; rw [three_frame i e (mid_mem W)]
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_comm (mid W) (b (peak e))]
  rfl

theorem delta_turn :
    delta (turn i e) = sine e.val (peak e) * ⟪b e.val,mid W⟫ -
      cosine e.val (peak e) * delta e := by
  change ⟪mid W,b (back e.val (peak e))⟫ = _
  rw [real_inner_comm,pair_back e.val (peak e),pair_other e.val (peak e),
    delta,real_inner_comm (b (peak e)) (mid W),div_eq_iff (sine_pos e.val (peak e)).ne']
  have eq := congrArg (fun c : ℝ => c * ⟪b e.val,mid W⟫) (sine_cosine e.val (peak e))
  nlinarith only [eq]

theorem turn_pair (x : Space d) (hi : ⟪b i.val,x⟫ = 0) :
    delta (turn i e) * ⟪b e.val,x⟫ + delta e * ⟪b (turn i e).val,x⟫ =
      sine e.val (peak e) * ⟪mid W,x⟫ := by
  change _ + delta e * ⟪b (other e.val (peak e)),x⟫ = _
  rw [delta_turn,pair_other,mid_frame i e x,hi]
  ring

/-- Only the last coordinate can disagree between two local linear
representatives that agree at the ends of the edge. -/
theorem mid_difference (x y : Space d) (hi : ⟪b i.val,x⟫ = ⟪b i.val,y⟫)
    (hj : ⟪b (across i e).val,x⟫ = ⟪b (across i e).val,y⟫) :
    ⟪mid W,x⟫ - ⟪mid W,y⟫ = delta e * (⟪b (peak e),x⟫ - ⟪b (peak e),y⟫) := by
  have eq : ⟪b e.val,x⟫ = ⟪b e.val,y⟫ := by
    change ⟪b (other i.val e.val),x⟫ = ⟪b (other i.val e.val),y⟫ at hj
    rw [pair_upper i.val e.val x,pair_upper i.val e.val y,hi,hj]
  rw [mid_frame i e x,mid_frame i e y,hi,eq]
  ring

end ProjectiveRigidity.Polytope
