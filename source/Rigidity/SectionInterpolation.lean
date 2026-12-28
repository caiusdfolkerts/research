module
public import Rigidity.SectionGraph

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face} {W : Third S}

variable [Fintype V] (x : Link S → ℝ) (i : Node W)

/-- Interpolation on the three vertices consisting of i and its two
neighbors in the section. -/
theorem section_interpolate :
    ∃ v : Space d, ⟪b i.val,v⟫ = x i.val ∧ ∀ e : Side i,
      ⟪b (across i e).val,v⟫ = x (across i e).val := by
  let a := firstSide i
  let v := x i.val • b i.val + cut i.val x a.val • b a.val +
    cut a.val (cut i.val x) (peak a) • b (peak a)
  have hi : ⟪b i.val,v⟫ = x i.val := by
    unfold v
    rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,b_unit,upper_orth,peak_orth a]
    ring
  have ha : ⟪b a.val,v⟫ = cut i.val x a.val := by
    unfold v
    rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,b_unit,upper_orth,real_inner_comm (b i.val),upper_orth]
    ring
  have hw : ⟪b (peak a),v⟫ = cut a.val (cut i.val x) (peak a) := by
    unfold v
    rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,b_unit,real_inner_comm (b i.val),peak_orth a,
      real_inner_comm (b a.val),upper_orth]
    ring
  have eq (e : Side i) : ⟪b e.val,v⟫ = cut i.val x e.val := by
    rcases intermediate a.val (peak a) e.property with h | h
    · rw [h,ha]
    · rw [h,pair_other,ha,hw]
      conv_lhs => rhs; rhs; rw [cut]
      rw [mul_div_cancel₀ _ (sine_pos a.val (peak a)).ne',add_sub_cancel]
  refine ⟨v,hi,fun e => ?_⟩
  change ⟪b (other i.val e.val),v⟫ = x (other i.val e.val)
  rw [pair_other,hi,eq,cut,mul_div_cancel₀ _ (sine_pos i.val e.val).ne',add_sub_cancel]

def localVector := (section_interpolate x i).choose
def value := x i.val / height i.val
def intercept := ⟪mid W,localVector x i⟫
def lastCoord (e : Side i) := cut e.val (cut i.val x) (peak e)

theorem localVector_self : ⟪b i.val,localVector x i⟫ = x i.val :=
  (section_interpolate x i).choose_spec.1

theorem localVector_next (e : Side i) :
    ⟪b (across i e).val,localVector x i⟫ = x (across i e).val :=
  (section_interpolate x i).choose_spec.2 e

theorem localVector_last (e : Side i) : ⟪b (peak e),localVector x i⟫ = lastCoord x i e := by
  symm
  exact twice_cut i.val e.val (peak e) x _ (localVector_self x i).symm
    (fun U le => (localVector_next x i ⟨U,le⟩).symm)

theorem intercept_difference (e : Side i) :
    intercept x i - intercept x (across i e) =
      delta e * (lastCoord x i e - lastCoord x (across i e) (returning i e)) := by
  have rev := localVector_next x (across i e) (returning i e)
  rw [across_return] at rev
  unfold intercept
  rw [mid_difference i e _ _ ((localVector_self x i).trans rev.symm)
    ((localVector_next x i e).trans (localVector_self x (across i e)).symm),
    localVector_last x i e]
  rw [← localVector_last x (across i e) (returning i e)]
  rfl

theorem relative_self : ⟪relative i,localVector x i⟫ = value x i - intercept x i := by
  rw [relative,inner_sub_left,site_pair,localVector_self]
  rfl

theorem relative_next (e : Side i) :
    ⟪relative (across i e),localVector x i⟫ = value x (across i e) - intercept x i := by
  rw [relative,inner_sub_left,site_pair,localVector_next]
  rfl

theorem intercept_action :
    (sectionGraph W).m i * intercept x i = (sectionGraph W).A (value x) i := by
  have eq := section_equilibrium (localVector x i) i
  rw [StressGraph.A,relative_self] at eq
  have row : (∑ e : Side i, sideWeight i e *
      (⟪relative (across i e),localVector x i⟫ - (value x i - intercept x i))) =
      ∑ e : Side i, sideWeight i e * (value x (across i e) - value x i) := by
    simp only [relative_next,sub_sub_sub_cancel_right]
  change (sectionGraph W).m i * _ + (∑ e : Side i, sideWeight i e *
      (⟪relative (across i e),localVector x i⟫ - (value x i - intercept x i))) = 0 at eq
  rw [row,mul_sub] at eq
  change _ = (sectionGraph W).m i * value x i +
      ∑ e : Side i, sideWeight i e * (value x (across i e) - value x i)
  linarith

end ProjectiveRigidity.Polytope
