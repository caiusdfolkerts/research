module

import diagonal_mixed_volumes
meta import diagonal_mixed_volumes

/-! Generated-code checks for the repeated-entry normalization, rational interval
bounds, and the natural-number enumerator used by the main characterization. -/

set_option autoImplicit false

namespace Diagonal.Geometry.ExecutableRationalSmoke

private def check (label : String) (accepted : Bool) : IO Unit := do
  unless accepted do
    throw (IO.userError ("Rational runtime check failed: " ++ label))
  IO.println ("PASS: " ++ label)

private def repeatedIndex : RationalTests.Labels 2 3 := ⟨![2, 1], by decide⟩

private def run : IO Unit := do
  check "The coefficient of x squared times y has mixed-entry multiplicity three"
    (decide (RationalTests.mRat repeatedIndex = 3))
  check "The planar unit mesh contains nine lattice points"
    (decide ((rationalGridPoints 2 1).card = 9))
  check "The planar unit mesh enumerates all 511 nonempty vertex choices"
    (decide ((rationalVertexChoices 2 1).card = 511))
  let m : Fin 2 → ℚ := ![1, 2]
  let w : Fin 2 → ℚ := ![2, 3]
  let q : Fin 2 → ℚ := ![1 / 3, 2 / 3]
  check "Multiplicity-adjusted upper numerator with positive interval radius"
    (decide (IntervalTests.upper m Finset.univ q (1/6) = 121/144))
  check "Multiplicity-adjusted lower energy with positive interval radius"
    (decide (IntervalTests.lower m w q (1/6) = 35/144))
  check "A rational net admits its exact diagonal bound"
    (decide (IntervalTests.Admitted m Finset.univ w (4/5) {q} 0))
  check "The same rational net rejects a smaller bound"
    (decide (¬ IntervalTests.Admitted m Finset.univ w (3/4) {q} 0))
  let good : RationalTests.Descriptor 1 0 := (Finset.univ, fun _ => 1, 4, 1024)
  let result := RationalTests.enumerate 1 0 (Encodable.encode good)
  check "The geometric enumerator returns the encoded full-numerator certificate in degree zero"
    (match result with
     | some (J, weights, a, l) => decide (J = Finset.univ ∧ (∀ i, weights i = 1) ∧ a = 4 ∧ l = 1024)
     | none => false)
  let bad : RationalTests.Descriptor 1 0 := (Finset.univ, fun _ => 1, 0, 0)
  check "The geometric enumerator rejects a zero bound on the positive entry"
    (RationalTests.enumerate 1 0 (Encodable.encode bad)).isNone
  let invalidWeight : RationalTests.Descriptor 1 1 := (∅, fun _ => 0, 0, 0)
  check "The enumerator rejects a zero diagonal weight"
    (RationalTests.enumerate 1 1 (Encodable.encode invalidWeight)).isNone
  IO.println "RATIONAL RUNTIME SMOKE CHECKS PASSED"

#eval run

end Diagonal.Geometry.ExecutableRationalSmoke
