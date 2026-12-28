module
import Rigidity
public meta import Lean.Util.CollectAxioms
public meta import Lean.Elab.Command
public meta import Lean.Meta.Basic
/- Check the public assertions after importing the library. Expand the nullity
and genericity clauses so the tests also pin down the dimension, quantifiers,
polynomial nonvanishing and neighborhood statement. -/
section
open ProjectiveRigidity ProjectiveRigidity.Framework MvPolynomial Set

example : ProjectiveOrbitAssertion 3 := theorem_1_1
example : AllDimensionsAssertion := theorem_1_2

example {n m : ℕ} (P : Framework 3 (Fin n) (Fin m)) (h : P.ConvexRealization) :
    ∃ p : MvPolynomial (Fin 4 × Fin 4) ℝ, p ≠ 0 ∧
      ∀ g : HomMatrix 3, P.Admissible g → eval (fun ij => g ij.1 ij.2) p ≠ 0 →
        Module.finrank ℝ (P.projectiveImage g).motions = 6 :=
  theorem_1_1 n m P h

example {n m : ℕ} (P : Framework 3 (Fin n) (Fin m)) (h : P.ConvexRealization)
    (U : Set (HomMatrix 3)) (op : IsOpen U) (one : (1 : HomMatrix 3) ∈ U) :
    ∃ g ∈ U, P.Admissible g ∧ Module.finrank ℝ (P.projectiveImage g).motions = 6 :=
  theorem_1_1_near P h U op one

example {d n m : ℕ} (hd : 3 ≤ d) (P : Framework d (Fin n) (Fin m))
    (h : P.ConvexRealization) :
    (∃ p : MvPolynomial (Fin (d+1) × Fin (d+1)) ℝ, p ≠ 0 ∧
      ∀ g : HomMatrix d, P.Admissible g → eval (fun ij => g ij.1 ij.2) p ≠ 0 →
        Module.finrank ℝ (P.projectiveImage g).motions = (d+1).choose 2) ∧
    ∀ Z, isRealComponent Z (realZariskiClosure {x | (P.atCoordinates x).ConvexRealization}) →
      ∃ p : MvPolynomial (Coordinates d (Fin n) (Fin m)) ℝ,
        (∃ x ∈ Z, eval x p ≠ 0) ∧
        ∀ x ∈ Z, eval x p ≠ 0 → Module.finrank ℝ (P.atCoordinates x).motions = (d+1).choose 2 :=
  ⟨(theorem_1_2 d hd).1 n m P h, (theorem_1_2 d hd).2 n m P h⟩

example {n m : ℕ} (P : Framework 4 (Fin n) (Fin m)) :
    P.GenericComponentNullity 10 := component_nullity_ten P

#print axioms ProjectiveRigidity.theorem_1_1
#print axioms ProjectiveRigidity.theorem_1_1_near
#print axioms ProjectiveRigidity.theorem_1_2
#print axioms ProjectiveRigidity.component_nullity_ten
#print axioms ProjectiveRigidity.Framework.projective_open
#print axioms ProjectiveRigidity.Framework.component_open
end

open Lean Elab Command
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some owner := env.header.moduleNames[idx.toNat]? | continue
    unless owner.getRoot == `Rigidity do continue
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    count := count + 1
  if count == 0 then throwError "No local declarations were checked"
  logInfo m!"Checked axiom dependencies of {count} local declarations."
