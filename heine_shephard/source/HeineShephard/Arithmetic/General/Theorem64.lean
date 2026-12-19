module

public import HeineShephard.Arithmetic.General.Algorithms

/-!
# Theorem 6.4 through the sign transducer

The cubic used here is defined by the complete one- and two-tape
computations with integer sign counters. Its primitive recursiveness follows
from the coefficientwise comparison with the geometric rational systems.
We then stabilize the I variable and add point bodies.
-/

@[expose] public section
noncomputable section
open VolumePolynomials MatrixMortality.Undecidability
open MixedVolume MixedVolume.CoefficientCoding MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic.General.Printed

def signedCubic (x : Six.Program) : RationalArray 17 3 :=
  tapePolynomial (machine x) (of_positive _ (machine_positive x))

theorem signedCubic_primrec (β : MultiIndex 17 3) :
    RationalPrimrec (fun x => signedCubic x β) := by
  apply ((algorithm_primrec (s := 1) (m := 4) β).comp machine_primrec).of_eq
  exact fun x => congrFun (tape_machine x) β

theorem signedCubic_squarefree (x : Six.Program) :
    SquarefreeAt ((coordinates (s := 1) (m := 4)).symm .I)
      (realArray (signedCubic x)) := by
  let _ := machine_proper x
  rw [signedCubic,tape_eq]
  exact polynomial_squarefree _

theorem signedCubic_iff (x : Six.Program) :
    realArray (signedCubic x) ∈ VolumeLocus 17 3 ↔ ¬ CodeHalts x := by
  let _ := machine_proper x
  exact (tape_iff (machine x) (of_positive _ (machine_positive x))).trans (machine_empty x)

def signedArray (b k : ℕ) (x : Six.Program) : RationalArray (17+b) (3+k) :=
  pad b (shifted ((coordinates (s := 1) (m := 4)).symm .I) k (signedCubic x))

theorem signedArray_primrec (b k : ℕ) (β : MultiIndex (17+b) (3+k)) :
    RationalPrimrec (fun x => signedArray b k x β) :=
  pad_primrec (shifted_primrec signedCubic_primrec
    ((coordinates (s := 1) (m := 4)).symm .I) k) b β

theorem signedArray_iff (b k : ℕ) (x : Six.Program) :
    realArray (signedArray b k x) ∈ VolumeLocus (17+b) (3+k) ↔ ¬ CodeHalts x := by
  rw [signedArray,pad_cast,shifted_cast,
    section_iff b k (by norm_num) _ (signedCubic_squarefree x)]
  exact signedCubic_iff x

theorem signed_codes (b k : ℕ) :
    ∃ emit : Six.Program → ArrayCode (17+b) (3+k), Primrec emit ∧
      (∀ x, rationalDecode (emit x) = signedArray b k x) ∧
      ∀ x, Realizable (emit x) ↔ ¬ CodeHalts x := by
  obtain ⟨emit,he,hc⟩ := output_program (signedArray_primrec b k)
  refine ⟨emit,he,hc,?_⟩
  intro x
  change realArray (rationalDecode (emit x)) ∈ _ ↔ _
  rw [hc]
  exact signedArray_iff b k x

theorem signed_reduction {n d : ℕ} (hn : 17 ≤ n) (hd : 3 ≤ d) :
    ∃ emit : Six.Program → ArrayCode n d, Primrec emit ∧
      ∀ x, Realizable (emit x) ↔ ¬ CodeHalts x := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨emit,he,_,hc⟩ := signed_codes b k
  exact ⟨emit,he,hc⟩

theorem signed_complete {n d : ℕ} (hn : 17 ≤ n) (hd : 3 ≤ d) :
    Completeness.CoREComplete (fun c : ArrayCode n d => Realizable c) := by
  obtain ⟨emit,he,hc⟩ := signed_reduction hn hd
  exact Completeness.complete_of_nonhalting_reduction
    (CoRE.realization_complement_re n d (by omega))
    ⟨emit,he.to_comp,fun x => (hc x).symm⟩

end HeineShephard.Arithmetic.General.Printed
