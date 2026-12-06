import Diagonal.Separation
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut checked : Nat := 0
  for (decl, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    let some owner := env.header.moduleNames[idx.toNat]? | continue
    unless (`Diagonal).isPrefixOf owner && info.isTheorem do continue
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    checked := checked + 1
  if checked == 0 then throwError "No project theorems were audited"
  logInfo m!"Audited {checked} project theorems and their transitive axiom dependencies."
