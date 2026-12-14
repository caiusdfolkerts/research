module
public import Rigidity.SectionInterpolation

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face} {W : Third S}

variable [Fintype V] (x : Link S → ℝ)

def sectionDefect (W : Third S) :=
  ∑ i : Node W, ∑ e : Side i, coeff i.val e.val *
    (value x (across i e) - value x i) * lastCoord x i e

theorem coeff_reverse (i : Node W) (e : Side i) :
    coeff (across i e).val (returning i e).val = coeff i.val e.val :=
  coeff_back i.val e.val

theorem defect_exchange (W : Third S) :
    sectionDefect x W = ∑ i : Node W, ∑ e : Side i,
      sideWeight i e * (value x (across i e) - value x i) * intercept x i := by
  let d (i : Node W) (e : Side i) :=
    coeff i.val e.val * (value x (across i e) - value x i) * lastCoord x i e -
    sideWeight i e * (value x (across i e) - value x i) * intercept x i
  have anti (i : Node W) (e : Side i) : d (across i e) (returning i e) = -d i e := by
    unfold d
    rw [across_return,coeff_reverse,sideWeight_reverse]
    have eq : sideWeight i e * (intercept x i - intercept x (across i e)) =
        coeff i.val e.val * (lastCoord x i e - lastCoord x (across i e) (returning i e)) := by
      rw [intercept_difference,sideWeight,← mul_assoc,div_mul_cancel₀ _ (delta_pos e).ne']
    have h := congrArg (fun t => (value x (across i e) - value x i) * t) eq
    linarith only [h]
  have e := sum_darts W d
  simp only [anti,Finset.sum_neg_distrib] at e
  have zero : ∑ i, ∑ u, d i u = 0 := by linarith
  simpa only [d,Finset.sum_sub_distrib,sub_eq_zero,sectionDefect] using zero

theorem defect_identity (W : Third S) :
    sectionDefect x W =
      (∑ i, (sectionGraph W).m i * (intercept x i)^2) - (sectionGraph W).Q (value x) := by
  rw [defect_exchange,StressGraph.Q,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul,← intercept_action]
  have e := intercept_action x i
  change _ = (sectionGraph W).m i * value x i +
      ∑ u : Side i, sideWeight i u * (value x (across i u) - value x i) at e
  rw [eq_sub_of_add_eq' e.symm]
  ring

theorem section_sign (W : Third S) : 0 ≤ sectionDefect x W ∧
    (sectionDefect x W = 0 → ∃ t : Space d,
      ∀ i : Link S, i.val ≤ W.val → x i = ⟪b i,t⟫) := by
  have := node_nonempty W
  obtain ⟨le,eq⟩ := (section_polygon W).equality (value x) (intercept x) (intercept_action x)
  rw [defect_identity]
  refine ⟨sub_nonneg.mpr le, fun h => ?_⟩
  obtain ⟨c,v,hv⟩ := eq (sub_eq_zero.mp h).symm
  refine ⟨v + (c - ⟪mid W,v⟫) • tip W,fun i hi => ?_⟩
  let j : Node W := ⟨i,hi⟩
  have e := hv j
  rw [relative,inner_sub_left] at e
  have same : ⟪site j.val,v + (c - ⟪mid W,v⟫) • tip W⟫ = value x j := by
    rw [inner_add_right,real_inner_smul_right,site_tip,e]
    ring
  change x j.val = ⟪b j.val,_⟫
  rw [← height_pair,same,value,mul_div_cancel₀ _ (height_pos j.val).ne']

end ProjectiveRigidity.Polytope
