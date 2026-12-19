module

import LeanExport.Parse
meta import LeanExport.Parse

/-!
# Compare two exports before running Comparator

This diagnostic compares the types of the requested theorems and every
other declaration in the statement export, including generated auxiliaries.
It can be run on a Challenge built directly by Lean, independently of Lake's
project settings. The trusted check is still Lake's sandboxed Comparator.
-/

open Lean

private def require (p : Bool) (msg : String) : IO Unit := do
  unless p do throw (IO.userError msg)

public def main (args : List String) : IO Unit := do
  let challenge :: solution :: names := args
    | throw (IO.userError "Expected two export paths followed by the target names")
  let targets := names.map String.toName
  require (targets.length == 29 && targets.eraseDups.length == targets.length)
    "Expected 29 distinct target names"
  let readData (path : String) := IO.FS.withFile path .read fun h =>
    LeanExport.parseStream (.ofHandle h)
  let ch ← readData challenge
  let so ← readData solution
  -- This constant occurs only in the placeholder proofs on the Challenge side.
  let placeholder := Name.mkSimple "sorryAx"
  require (ch.constMap.contains placeholder) "Expected a statement export with placeholders"
  require (!so.constMap.contains placeholder) "Placeholder dependency in Solution"
  let mut common := 0
  for name in targets do
    let some (.thmInfo a) := ch.constMap[name]?
      | throw (IO.userError s!"Missing theorem in Challenge: {name}")
    let some (.thmInfo b) := so.constMap[name]?
      | throw (IO.userError s!"Missing theorem in Solution: {name}")
    require (a.levelParams == b.levelParams && a.type == b.type) s!"Type mismatch: {name}"
    require (a.value != b.value) s!"Expected a separate proof: {name}"
  for (name, decl) in ch.constMap do
    if name == placeholder || targets.contains name then continue
    let some other := so.constMap[name]?
      | throw (IO.userError s!"Missing auxiliary declaration in Solution: {name}")
    require (decl == other) s!"Declaration mismatch: {name}"
    common := common + 1
  require (common > 0) "Empty comparison"
  IO.println s!"Equal theorem types: {targets.length}."
  IO.println s!"Equal supporting declarations: {common}."
  IO.println "The solution export has no placeholder dependency."
