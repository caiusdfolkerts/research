import Diagonal.Results
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Audit all declarations belonging to the project, including opaque proofs
whose exported constant information differs from their defining module. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let required := #[`Diagonal.Geometry.polynomial_iff, `Diagonal.Geometry.polynomial_iff_enumerated,
    `Diagonal.Geometry.realizes_iff_sharp_diagonals, `Diagonal.Geometry.geometric_grid_bracket,
    `Diagonal.Geometry.geometric_grid_limits, `Diagonal.Geometry.sharpConstant_attained,
    `Diagonal.Geometry.polynomial_iff_sharp, `Diagonal.Geometry.polynomial_zero_dim,
    `Diagonal.Geometry.polynomial_no_labels, `Diagonal.Geometry.mixedLocus_iff_full_sharp,
    `Diagonal.Geometry.FinitePrecision.geometric_mesh_precision]
  for decl in required do
    unless env.contains decl do throwError "Missing principal declaration {decl}"
  let mut checked : Nat := 0
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    let some owner := env.header.moduleNames[idx.toNat]? | continue
    unless (`Diagonal).isPrefixOf owner do continue
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    checked := checked + 1
  if checked == 0 then throwError "No project declarations were audited"
  logInfo m!"Audited {checked} project declarations and their transitive axiom dependencies."
