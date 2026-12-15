import Lean.Replay

/-!
# Kernel replay of the project

Build the root, then run
`LEAN_NUM_THREADS=1 lake env lean --run tests/Replay.lean`.
An optional project module name selects its transitive closure instead.

Read each project module's private declarations, as in Lean's `leanchecker`.
Load external dependencies just once, then let the kernel replay the
project declarations in dependency order. This checks the project against
the imported libraries. It does not recheck the libraries themselves.
-/

open Lean

namespace ProjectReplay

/-- All project files use the module system. Require the final private
part, which includes the earlier parts as well. -/
def readProjectModule (name : Name) : IO ModuleData := do
  let file ← findOLean name
  let parts ← readModuleDataParts #[file,
    OLeanLevel.server.adjustFileName file, OLeanLevel.private.adjustFileName file]
  let some (data, _) := parts.back? |
    throw <| IO.userError s!"Missing declaration data for {name}"
  return data

def run (target : Name) : IO Unit := do
  unless (`SHGH36).isPrefixOf target do
    throw <| IO.userError s!"Expected a project module, got {target}"
  let mut pending := [target]
  let mut modules : NameSet := {}
  let mut libraries : NameSet := {}
  let mut duplicates : Nat := 0
  let mut decls : Std.HashMap Name ConstantInfo := {}
  repeat
    let name :: rest := pending | break
    pending := rest
    if modules.contains name then continue
    modules := modules.insert name
    let data ← readProjectModule name
    for imp in data.imports do
      if (`SHGH36).isPrefixOf imp.module then
        pending := imp.module :: pending
      else
        libraries := libraries.insert imp.module
    for ci in data.constants do
      -- Lean's replay skips unsafe and partial declarations. Refuse both.
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Cannot replay {ci.name} from {name}"
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Project axiom {ci.name} in {name}"
      -- Two imports can independently generate the same equational theorem.
      -- Unlike matching by name and type, this also compares their proofs.
      if let some other := decls[ci.name]? then
        unless other == ci do
          throw <| IO.userError s!"Conflicting duplicate declaration {ci.name} in {name}"
        duplicates := duplicates + 1
        continue
      decls := decls.insert ci.name ci
  if decls.isEmpty then throw <| IO.userError "No project declarations found"
  let imports := libraries.toArray.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (trustLevel := 0)
  if env.header.moduleNames.any ((`SHGH36).isPrefixOf ·) then
    throw <| IO.userError "Project modules present in external dependencies"
  for (name, _) in decls do
    if (env.find? name).isSome then
      throw <| IO.userError s!"Declaration {name} already present in imports"
  IO.println s!"Replaying {decls.size} distinct declarations from {modules.toArray.size} modules"
  if duplicates > 0 then
    IO.println s!"Verified {duplicates} identical copies"
  (← IO.getStdout).flush
  let checked ← env.toKernelEnv.replay decls
  for (name, _) in decls do
    if (checked.find? name).isNone then
      throw <| IO.userError s!"Missing {name} after replay"
  IO.println s!"Kernel replay passed for {target}"

end ProjectReplay

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let target ← match args with
    | [] => pure `SHGH36
    | [name] => pure name.toName
    | _ => throw <| IO.userError "Usage: lean --run tests/Replay.lean [SHGH36.Module]"
  ProjectReplay.run target
