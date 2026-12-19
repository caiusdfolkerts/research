module

public import HeineShephard.Curvature.CertificateEnumeration

/-!
# Finite proofs of rational nonmembership

A proof either points to a negative coefficient, or exhibits a rational
ball, its level and sum-of-squares identity, and the failure of (1.2)
in rational arithmetic. The input can encode any positive dimensions.
-/

@[expose] public section

namespace HeineShephard.Curvature.Checker

open MixedVolume.Represented VolumePolynomials

abbrev ArrayData := ℕ × ℕ × List ℚ
abbrev ProofData := List ℚ × ℚ × Trial

def Negative (n d : ℕ) (q : List ℚ) : Prop :=
  ¬AllMem (Data.indices n d) (fun w => ¬Data.coordinate d q w < 0)

instance (n d : ℕ) (q : List ℚ) : Decidable (Negative n d q) := by
  unfold Negative
  infer_instance

def mass (n d : ℕ) (q : List ℚ) : ℚ :=
  ((Data.indices n d).map fun w => Data.coordinate d q w).sum

def Violated (n d : ℕ) (q a : List ℚ) (r : ℚ) : Prop :=
  let z := mass n d q
  ((Data.indices n d).map fun w =>
    (Data.coordinate d q w - z * Data.coordinate d a w) ^ 2).sum < r ^ 2 * z ^ 2

instance (n d : ℕ) (q a : List ℚ) (r : ℚ) : Decidable (Violated n d q a r) := by
  unfold Violated
  dsimp only
  infer_instance

def Reject (x : ArrayData × ProofData) : Prop :=
  0 < x.1.1 ∧ 0 < x.1.2.1 ∧
    (Negative x.1.1 x.1.2.1 x.1.2.2 ∨
      CheckBall ((x.1.1,x.1.2.1,x.2.1,x.2.2.1),x.2.2.2) ∧
      Violated x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1)

instance : DecidablePred Reject := by intro x; unfold Reject; infer_instance

theorem reject_effective : EffectivePred Reject := by
  have hn : PrimitivePred (fun x : ArrayData × ProofData => 0 < x.1.1) := by fun_prop
  have hd : PrimitivePred (fun x : ArrayData × ProofData => 0 < x.1.2.1) := by fun_prop
  have hg : PrimitivePred (fun x : ArrayData × ProofData =>
      Negative x.1.1 x.1.2.1 x.1.2.2) := by unfold Negative; fun_prop
  have hb := checkBall_effective.comp (f := fun x : ArrayData × ProofData =>
    ((x.1.1,x.1.2.1,x.2.1,x.2.2.1),x.2.2.2)) (by fun_prop)
  have hv : PrimitivePred (fun x : ArrayData × ProofData =>
      Violated x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1) := by unfold Violated mass; fun_prop
  exact hn.effective.and (hd.effective.and (hg.effective.or (hb.and hv.effective)))

theorem negative_iff (n d : ℕ) (q : List ℚ) :
    Negative n d q ↔ ∃ a, Uniform.coefficients n d q a < 0 := by
  simp only [Negative, Data.all_indices, Data.coordinate_multi, not_forall, not_not]

theorem violated_iff (n d : ℕ) (q a : List ℚ) (r : ℚ) :
    Violated n d q a r ↔
      let c := Uniform.coefficients n d q
      let z := ∑ i, c i
      (∑ i, (c i - z * Uniform.coefficients n d a i) ^ 2) < r ^ 2 * z ^ 2 := by
  simp only [Violated, mass, Data.sum_indices, Data.coordinate_multi]

theorem rejection_iff (n d : ℕ) (q : List ℚ) :
    (∃ z, Reject ((n,d,q),z)) ↔ 0 < n ∧ 0 < d ∧
      (fun i => (Uniform.coefficients n d q i : ℝ)) ∉ VolumeLocus n d := by
  constructor
  · rintro ⟨⟨a,r,t⟩,hn,hd,hg | ⟨hb,hv⟩⟩
    · exact ⟨hn,hd,(rational_nonmember_iff hd _).mpr (Or.inl ((negative_iff n d q).mp hg))⟩
    · have he := ((checkBall_iff n d a r).mp ⟨t,hb⟩).2.2
      obtain ⟨hr,hc⟩ := (certified_ball_iff hd _ _).mp he
      exact ⟨hn,hd,(rational_nonmember_iff hd _).mpr
        (Or.inr ⟨_,r,hr,hc,(violated_iff n d q a r).mp hv⟩)⟩
  · rintro ⟨hn,hd,h⟩
    rcases (rational_nonmember_iff hd _).mp h with hg | ⟨a,r,hr,hc,hv⟩
    · exact ⟨([],0,0,0,[],[]),hn,hd,Or.inl ((negative_iff n d q).mpr hg)⟩
    obtain ⟨l,rfl⟩ := Uniform.coefficients_surjective n d a
    obtain ⟨t,ht⟩ := (checkBall_iff n d l r).mpr
      ⟨hn,hd,(certified_ball_iff hd _ _).mpr ⟨hr,hc⟩⟩
    exact ⟨(l,r,t),hn,hd,Or.inr ⟨ht,(violated_iff n d q l r).mpr hv⟩⟩

/-- Uniform semidecision by finite rational proofs in all positive dimensions. -/
theorem rational_nonmembership_re : REPred (fun c : Code ArrayData =>
    let x := decode c
    0 < x.1 ∧ 0 < x.2.1 ∧
      (fun i => (Uniform.coefficients x.1 x.2.1 x.2.2 i : ℝ)) ∉ VolumeLocus x.1 x.2.1) := by
  apply (effective_exists_re reject_effective).of_eq
  intro c
  exact rejection_iff _ _ _

end HeineShephard.Curvature.Checker
