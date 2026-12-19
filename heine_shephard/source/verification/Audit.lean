module

public import Lean.Environment
import Lean.Util.FoldConsts
import LeanExport.Basic
meta import LeanExport.Basic

/-!
# Audit all proof dependencies, including non-exported declarations

Run with `lake env lean --run source/verification/Audit.lean` after building Solution.
Three optional positional filenames record the module owners, generated runtime
names and complete logical export for replay, in that order.

This program imports private module data without loading elaborator extensions,
then walks the types and bodies of *every* declaration from every project
module in Solution's import closure. Its roots are file owners, not the
namespaces of the theorems. This matters for lemmas added to library namespaces.
-/

open Lean

private def libraries : Array Name :=
  #[`Solution, `HeineShephard, `VolumePolynomials,
    `matrix_mortality, `mixed_volume, `TauCeti, `PaperLib]

private def permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

private def require (p : Bool) (msg : String) : IO Unit := do
  unless p do throw (IO.userError msg)

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Solution }] {} (trustLevel := 0)
    (loadExts := false) (level := .private)
  let names := env.header.moduleNames
  require (!names.contains `Challenge) "Solution depends on Challenge"
  let owners := names.filter fun n => libraries.contains n.getRoot
  let owners := owners.qsort Name.lt
  let paths := args
  if let path :: _ := paths then
    IO.FS.writeFile path (String.join (owners.toList.map fun m => s!"{m}\n"))
  let mut counts : Std.HashMap Name Nat := {}
  let mut roots : Array Name := #[]
  let mut privateCount := 0
  let mut thmCount := 0
  let mut runtime : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := names[idx.toNat]!
    unless libraries.contains owner.getRoot do continue
    counts := counts.insert owner.getRoot (counts.getD owner.getRoot 0 + 1)
    if isPrivateName name then privateCount := privateCount + 1
    if let .thmInfo _ := info then thmCount := thmCount + 1
    if let .axiomInfo _ := info then throw (IO.userError s!"Local axiom {name} in {owner}")
    if info.isUnsafe || info.isPartial then
      require (name.toString.endsWith ".ctorIdx._impl" || name.toString.endsWith "._unsafe_rec")
        s!"Unexpected unsafe or partial declaration {name} in {owner}"
      runtime := runtime.push name
    else
      roots := roots.push name
  IO.println s!"Generated constructor or recursion implementations: {runtime.size}."
  if let _ :: dest :: _ := paths then
    IO.FS.writeFile dest (String.join (runtime.toList.map fun m => s!"{m}\n"))
  for lib in libraries do
    require (owners.any fun n => n.getRoot == lib) s!"Missing library {lib}"
    let n := (owners.filter (·.getRoot == lib)).size
    let k := counts.getD lib 0
    IO.println s!"{lib}: {n} modules, {k} declarations"
  require (roots.size > 0 && privateCount > 0 && thmCount > 0) "Incomplete private import"
  IO.println s!"Auditing {roots.size + runtime.size} local declarations, including {privateCount} private names."
  IO.println s!"Theorem declarations among these: {thmCount}."
  let mut seen : Std.HashSet Name := {}
  let mut foundAxioms : NameSet := {}
  -- Process all logical definitions first. A generated implementation is
  -- checked only after establishing that the proof graph does not use it.
  for (start, logical) in [(roots, true), (runtime, false)] do
    let mut todo := start
    while !todo.isEmpty do
      let name := todo.back!
      todo := todo.pop
      if seen.contains name then continue
      seen := seen.insert name
      let some info := env.find? name | throw (IO.userError s!"Missing constant {name}")
      if logical then
        require (!info.isUnsafe) s!"Logical dependency on unsafe declaration {name}"
        require (!info.isPartial) s!"Logical dependency on partial declaration {name}"
      if let .inductInfo i := info then
        for dep in i.all ++ i.ctors do
          unless seen.contains dep do todo := todo.push dep
      if let .axiomInfo _ := info then
        require (permitted.contains name) s!"Unexpected dependency on axiom {name}"
        foundAxioms := foundAxioms.insert name
      for dep in info.getUsedConstantsAsSet do
        unless seen.contains dep do todo := todo.push dep
  IO.println s!"Transitive closure: {seen.size} declarations."
  IO.println s!"Axioms: {foundAxioms.toList}."
  IO.println "Audit passed."
  if let _ :: _ :: dest :: _ := paths then
    IO.println s!"Exporting {roots.size} logical roots with all dependencies."
    (← IO.getStdout).flush
    IO.FS.withFile dest .write fun out => do
      IO.withStdout (.ofHandle out) do
        LeanExport.dumpEnv env (some (roots.qsort Name.lt).toList)
    IO.println "Complete logical export written."
