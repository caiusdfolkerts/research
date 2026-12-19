module

public import HeineShephard.Arithmetic.Reduction
public import VolumePolynomials.BinarySemialgebraic

/-! # Bounds in Question 2

Padding by point bodies is an exact computable many-one reduction.
The finite two-body inequalities are primitive-recursively testable on
the same coefficient codes as Theorem 6.4. -/

@[expose] public section
noncomputable section
open VolumePolynomials MixedVolume MixedVolume.CoefficientCoding MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic

def membership (n d : ℕ) (c : ArrayCode n d) : Prop := CoefficientCoding.Realizable c

theorem decode_primrec {n d : ℕ} (i : MultiIndex n d) :
    RationalPrimrec (fun c : ArrayCode n d => rationalDecode c i) :=
  RationalPrimrec.eval.comp (Primrec.fin_app.comp Primrec.id (Primrec.const (coordinateEquiv n d i)))

theorem padding_reduction {m n : ℕ} (d : ℕ) (hm : m ≤ n) : membership m d ≤₀ membership n d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨emit,he,hd⟩ := output_program
    (pad_primrec (c := rationalDecode (n := m) (d := d)) decode_primrec k)
  refine ⟨emit,he.to_comp,?_⟩
  intro c
  change realDecode c ∈ VolumeLocus m d ↔ realArray (rationalDecode (emit c)) ∈ _
  rw [hd,pad_cast,pad_iff]
  rfl

theorem rational_le {α : Type} [Primcodable α] {u v : α → ℚ}
    (hu : RationalPrimrec u) (hv : RationalPrimrec v) :
    PrimrecPred (fun c => (u c : ℝ) ≤ (v c : ℝ)) := by
  apply (Six.rational_pos (hu.sub hv)).not.of_eq
  intro c
  simp only [sub_pos,not_lt,Rat.cast_le]

theorem binary_coordinate_primrec {d : ℕ} (i : Fin (d+1)) :
    ∃ u : ArrayCode 2 d → ℚ, RationalPrimrec u ∧
      ∀ c, (u c : ℝ) = binaryNormalizedSequence (realDecode c) i := by
  refine ⟨_,(decode_primrec (binaryIndex d i)).div (const (d.choose i : ℚ)),?_⟩
  intro c
  rw [binaryNormalizedSequence_apply,realDecode,Rat.cast_div,Rat.cast_natCast]

theorem binary_primrec {d : ℕ} (hd : 0 < d) :
    PrimrecPred (membership 2 d) := by
  let v (c : ArrayCode 2 d) (i : Fin (d+1)) := binaryNormalizedSequence (realDecode c) i
  have h₁ : PrimrecPred (fun c => ∀ i, 0 ≤ v c i) := by
    apply Six.finite_all
    intro i
    obtain ⟨u,hu,he⟩ := binary_coordinate_primrec i
    exact (rational_le (const 0) hu).of_eq fun c => by simp [v,he]
  have h₂ : PrimrecPred (fun c => ∀ p : BinaryAdmissiblePair d,
      v c ⟨p.1.1.val-1,by have := p.1.1.isLt;omega⟩ *
        v c ⟨p.1.2.val+1,by have := p.2.2.2;omega⟩ ≤ v c p.1.1 * v c p.1.2) := by
    apply Six.finite_all
    intro p
    obtain ⟨w,hw,hw'⟩ := binary_coordinate_primrec
      (⟨p.1.1.val-1,by have := p.1.1.isLt;omega⟩ : Fin (d+1))
    obtain ⟨x,hx,hx'⟩ := binary_coordinate_primrec
      (⟨p.1.2.val+1,by have := p.2.2.2;omega⟩ : Fin (d+1))
    obtain ⟨y,hy,hy'⟩ := binary_coordinate_primrec p.1.1
    obtain ⟨z,hz,hz'⟩ := binary_coordinate_primrec p.1.2
    apply (rational_le (hw.mul hx) (hy.mul hz)).of_eq
    intro c
    simp only [v,Rat.cast_mul,hw',hx',hy',hz']
  apply (h₁.and h₂).of_eq
  intro c
  rw [membership,CoefficientCoding.Realizable,twoBody_realizable_iff hd]
  change _ ↔ realDecode c ∈ {u | BinarySequences.Criterion d (binaryNormalizedSequence u)}
  rw [binaryCriterion_set_eq]
  simp only [v,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,binaryLeftPolynomial,
    binaryRightPolynomial,MvPolynomial.eval_mul,eval_binaryCoordinatePolynomial]

theorem few_decidable {n d : ℕ} (hn : n ≤ 2) (hd : 0 < d) :
    ComputablePred (membership n d) :=
  ComputablePred.computable_of_manyOneReducible (padding_reduction d hn)
    (binary_primrec hd).computablePred

theorem many_undecidable {n d : ℕ} (hn : 17 ≤ n) (hd : 3 ≤ d) :
    ¬ ComputablePred (membership n d) :=
  Completeness.not_computable_of_nonhalting_reduction (nonhalting_reduction hn hd)

/-- The first undecidable size is between three and seventeen,
inclusive. At all larger sizes the problem remains undecidable. -/
theorem threshold {d : ℕ} (hd : 3 ≤ d) :
    ∃ m : ℕ, 3 ≤ m ∧ m ≤ 17 ∧ ∀ n : ℕ, (¬ ComputablePred (membership n d)) ↔ m ≤ n := by
  classical
  have he : ∃ n, ¬ ComputablePred (membership n d) :=
    ⟨17,many_undecidable le_rfl hd⟩
  let m := Nat.find he
  have hm : ¬ ComputablePred (membership m d) := Nat.find_spec he
  refine ⟨m,?_,Nat.find_min' he (many_undecidable le_rfl hd),?_⟩
  · by_contra! h
    exact hm (few_decidable (by omega) (by omega))
  intro n
  exact ⟨Nat.find_min' he,fun h hc =>
    hm (ComputablePred.computable_of_manyOneReducible (padding_reduction d h) hc)⟩

theorem question_two_bounds :
    ∃ m : ℕ, 3 ≤ m ∧ m ≤ 17 ∧ ∀ n : ℕ, (¬ ComputablePred (membership n 3)) ↔ m ≤ n :=
  threshold le_rfl

end HeineShephard.Arithmetic
