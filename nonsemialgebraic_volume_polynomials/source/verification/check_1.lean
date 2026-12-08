module
import all verification.internal.axioms
public meta import Lean.Util.CollectAxioms
public meta import Lean.Elab.Command
public meta import Lean.Meta.Basic
open Lean Elab Command
run_cmd do
  let env := (← getEnv).setExporting false
  let localModules := #[`nonsemialgebraic_volume_polynomials, `nonsemialgebraic_volume_polynomials.proof_part_01, `nonsemialgebraic_volume_polynomials.proof_part_02, `nonsemialgebraic_volume_polynomials.proof_part_03, `nonsemialgebraic_volume_polynomials.proof_part_04, `nonsemialgebraic_volume_polynomials.proof_part_05, `nonsemialgebraic_volume_polynomials.proof_part_06, `nonsemialgebraic_volume_polynomials.proof_part_07, `nonsemialgebraic_volume_polynomials.all, `verification.internal.axioms]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some owner := env.header.moduleNames[idx.toNat]? | continue
    unless localModules.contains owner do continue
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    count := count + 1
  if count == 0 then throwError "No local declarations were checked"
  logInfo m!"Checked axiom dependencies of {count} local declarations."
