module
public import Rigidity.SectionDefect

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

def flux (x : Link S → ℝ) (i : Link S) (U : Link i.val) :=
  height i * cut i x U - x i * cut i height U

theorem flux_eq (x : Link S → ℝ) {W : Third S} (i : Node W) (e : Side i) :
    flux x i.val e.val =
      coeff i.val e.val * (value x (across i e) - value x i) := by
  change _ = coeff i.val e.val * (x (other i.val e.val) / height (other i.val e.val)
    - x i.val / height i.val)
  unfold flux coeff cut
  have hi := height_pos i.val
  have hj := height_pos (other i.val e.val)
  have s := sine_pos i.val e.val
  field_simp
  ring

theorem local_defect (x : Link S → ℝ) (i : Link S) :
    height i * quad (cut i x) - ((dim S : ℝ) - 2) * (H x i * x i) =
      ∑ U : Link i.val, ∑ T : Link U.val,
        mass T.val * (flux x i U * cut U (cut i x) T) := by
  rw [← mul_assoc,← H_cut_pair i x,quad,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun U _ => ?_
  change height i * (form mass (cut i x) U * _) - form mass (cut i x) U * _ * _ = _
  rw [form,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold flux
  ring

/-- The discrepancy between the global and restricted quadratic forms is
a sum of polygon discrepancies, weighted by positive lower-face masses. -/
theorem comparison_identity (x : Link S → ℝ) :
    localSum x - ((dim S : ℝ) - 2) * quad x =
      ∑ W : Third S, mass W.val * sectionDefect x W := by
  rw [localSum,quad,Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [local_defect]
  rw [sum_sections S (fun i U T => mass T.val * (flux x i U * cut U (cut i x) T))]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [sectionDefect,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [flux_eq x i e]
  rfl

theorem comparison (S : P.Face) : Comparison S := by
  intro x
  have pos (W : Third S) : 0 ≤ mass W.val * sectionDefect x W :=
    mul_nonneg (mass_pos _).le (section_sign x W).1
  refine ⟨sub_nonneg.mp ((comparison_identity x).symm ▸
    Finset.sum_nonneg (s := Finset.univ) (fun W _ => pos W)),fun h => ?_⟩
  have z := comparison_identity x
  rw [h,sub_self] at z
  intro T le rank
  let W : Third S := ⟨T,le,rank⟩
  have hW := (Finset.sum_eq_zero_iff_of_nonneg (fun R _ => pos R)).mp z.symm W
    (Finset.mem_univ _)
  exact (section_sign x W).2 ((mul_eq_zero.mp hW).resolve_left (mass_pos _).ne')

/-- Polar signature for all face links of dimension at least two,
including the exact nullspace in the nonsimplicial case. -/
theorem polar_signature (S : P.Face) (hd : 2 ≤ dim S) : Signature S := by
  induction S using (measure (dim (P := P))).wf.induction with
  | h S ih =>
    rcases hd.eq_or_lt with e | lt
    · exact signature_two e.symm
    exact signature_step lt (fun i => ih i.val (dim_lt i.property.lt)
      (by have := i.property.dim_eq; omega)) (comparison S)

end ProjectiveRigidity.Polytope
