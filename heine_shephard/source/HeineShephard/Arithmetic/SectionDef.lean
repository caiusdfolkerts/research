module

public import HeineShephard.Arithmetic.Detection
public import HeineShephard.Formal.Field

/-! The shear section is a definable map of coefficient arrays.
All constants in its formation are rational. -/

@[expose] public section
noncomputable section
open VolumePolynomials FirstOrder

namespace HeineShephard.Arithmetic.Shear

variable {L : Language} [L.Structure ℝ] {A : Set ℝ} [FieldDefs L A]
  {ι : Type} {a v : (ι → ℝ) → ℝ}

theorem def_sum {κ : Type} {f : κ → (ι → ℝ) → ℝ}
    (s : Finset κ) (h : ∀ i, A.DefinableFun L (f i)) :
    A.DefinableFun L (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Set.DefinableFun.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem def_two : A.DefinableFun L (fun _ : ι → ℝ => (2 : ℝ)) := by
  simpa using (Set.DefinableFun.nat (ι := ι) (A := A) (L := L) 2)

theorem def_four : A.DefinableFun L (fun _ : ι → ℝ => (4 : ℝ)) := by
  simpa using (Set.DefinableFun.nat (ι := ι) (A := A) (L := L) 4)

theorem def_six : A.DefinableFun L (fun _ : ι → ℝ => (6 : ℝ)) := by
  simpa using (Set.DefinableFun.nat (ι := ι) (A := A) (L := L) 6)

theorem def_table (ha : A.DefinableFun L a) (hv : A.DefinableFun L v)
    (i j k : Label Unit Unit) :
    A.DefinableFun L (fun x => (diagram (a x) (v x)).table i j k) := by
  cases i <;> cases j <;> cases k <;> simp [diagram,Diagram.table] <;>
    first | exact Set.DefinableFun.zero | exact Set.DefinableFun.one |
      exact def_two.mul ha | exact def_two.mul hv

theorem def_cubic (ha : A.DefinableFun L a) (hv : A.DefinableFun L v)
    (α : MultiIndex 4 3) : A.DefinableFun L (fun x => H (a x) (v x) α) := by
  unfold H cubic
  apply def_sum
  intro p
  by_cases h : counts p = α
  · simp only [h,ite_true]
    exact (def_table ha hv _ _ _).div def_six
  · simp only [ite_eq_right h]
    exact Set.DefinableFun.zero

theorem def_lifted (ha : A.DefinableFun L a) (hv : A.DefinableFun L v)
    (m k : ℕ) : A.DefinableMap L (fun x => lifted m k (a x) (v x)) := by
  intro β
  unfold lifted pad
  apply def_sum
  intro α
  by_cases h : Finsupp.mapDomain (Fin.castAdd m) (exponent α) = exponent β
  · simp only [h,ite_true]
    unfold shifted
    apply def_sum
    intro γ
    by_cases h' : shift 3 k γ = α
    · simp only [h',ite_true]
      exact def_cubic ha hv _
    · simp only [ite_eq_right h']
      exact Set.DefinableFun.zero
  · simp only [ite_eq_right h]
    exact Set.DefinableFun.zero

variable {m k : ℕ}

theorem def_eligible (h : A.Definable L (VolumeLocus (4+m) (3+k)))
    (ha : A.DefinableFun L a) (hv : A.DefinableFun L v) :
    A.Definable L {x | eligible m k (a x) (v x)} :=
  ((Set.DefinableFun.one.div def_two).lt ha).inter (h.preimage_map (def_lifted ha hv m k))

end HeineShephard.Arithmetic.Shear
