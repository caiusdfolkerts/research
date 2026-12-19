module

public import HeineShephard.Arithmetic.Threshold

/-! The lower bound of Theorem 6.4 also holds when the input domain
is restricted, in advance, to coefficientwise nonnegative rational arrays.
We send any negative entry to the explicit obstruction x^d + y^d. -/

@[expose] public section
noncomputable section
open VolumePolynomials MatrixMortality.Undecidability
open MixedVolume MixedVolume.CoefficientCoding

namespace HeineShephard.Arithmetic

def binaryObstruction (d : ℕ) : RationalArray 2 d :=
  fun α => if (α.val 1).val = 0 ∨ (α.val 1).val = d then 1 else 0

theorem obstruction_value {d i : ℕ} (hi : i ≤ d) :
    binaryNormalizedSequence (realArray (binaryObstruction d)) i =
      (if i = 0 ∨ i = d then (1:ℝ) else 0) / d.choose i := by
  simp [binaryNormalizedSequence,hi,binaryIndex,realArray,binaryObstruction,apply_ite]

theorem obstruction_bad {d : ℕ} (hd : 2 ≤ d) :
    realArray (binaryObstruction d) ∉ VolumeLocus 2 d := by
  intro hc
  have hu := ((twoBody_realizable_iff (by omega) _).mp hc).noInternalZeros
    0 1 d (by omega) (by omega) le_rfl
  rw [obstruction_value (by omega : 0 ≤ d),obstruction_value (le_refl d),
    obstruction_value (by omega : 1 ≤ d)] at hu
  norm_num [show 1 ≠ d by omega] at hu

theorem obstruction_nonnegative (d : ℕ) (i : MultiIndex 2 d) :
    0 ≤ binaryObstruction d i := by unfold binaryObstruction; split <;> norm_num

theorem nonnegative_obstruction {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ∃ bad : NonnegativeArray n d, ¬ membership n d bad.val := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hnn (i) : 0 ≤ pad k (binaryObstruction d) i := by
    exact Finset.sum_nonneg fun j _ => by
      split
      · exact obstruction_nonnegative d j
      · exact le_rfl
  obtain ⟨bad,hb⟩ := nonnegative_input_coverage _ hnn
  refine ⟨bad,?_⟩
  change realArray (rationalDecode bad.val) ∉ VolumeLocus (2+k) d
  rw [hb,pad_cast,pad_iff]
  exact obstruction_bad hd

theorem nonnegative_emission {n d : ℕ} (hn : 17 ≤ n) (hd : 3 ≤ d) :
    ∃ emit : Six.Program → ArrayCode n d, Primrec emit ∧
      (∀ e, Nonnegative (emit e)) ∧ (∀ e, membership n d (emit e) ↔ ¬ CodeHalts e) := by
  obtain ⟨bad,hb⟩ := nonnegative_obstruction (by omega : 2 ≤ n) (by omega : 2 ≤ d)
  obtain ⟨p,hp,he⟩ := emit_reduction hn hd
  let emit (e : Six.Program) := if Nonnegative (p e) then p e else bad.val
  have hu : Primrec emit :=
    Primrec.ite ((nonnegative_primrec n d).comp hp) hp (Primrec.const _)
  refine ⟨emit,hu,?_,?_⟩
  · intro e
    unfold emit
    split
    · assumption
    · exact bad.property
  intro e
  rw [← he]
  unfold emit
  split
  · exact Iff.rfl
  rename_i h
  exact iff_of_false hb (fun hc => h (realizable_nonnegative hc))

/-- Completeness on the promised input type itself. -/
theorem nonnegative_complete {n d : ℕ} (hn : 17 ≤ n) (hd : 3 ≤ d) :
    Completeness.CoREComplete (fun c : NonnegativeArray n d => membership n d c.val) := by
  obtain ⟨p,hp,hnn,he⟩ := nonnegative_emission hn hd
  have hu : Primrec (fun e => (⟨p e,hnn e⟩ : NonnegativeArray n d)) :=
    Primrec.subtype_mk hp (hp := nonnegative_primrec n d)
  exact Completeness.complete_of_nonhalting_reduction
    (CoRE.nonnegative_realization_complement_re n d (by omega))
    ⟨_,hu.to_comp,fun e => (he e).symm⟩

theorem no_partial_decider {n d : ℕ} (hn : 17 ≤ n) (hd : 3 ≤ d) :
    ¬ ∃ decision : ArrayCode n d →. Bool, Partrec decision ∧
      ∀ c, Nonnegative c → ∃ answer : Bool,
        answer ∈ decision c ∧ (answer = true ↔ membership n d c) := by
  obtain ⟨p,hp,hnn,he⟩ := nonnegative_emission hn hd
  exact Completeness.no_partial_decider_on_promise p hp.to_comp hnn he

end HeineShephard.Arithmetic
