-- Use a non-module import so that Lean loads private declarations of every
-- transitive dependency, including proofs used only by private lemmas.
import SHGH36

/-!
# Axiom audit of the whole project

After building the root, run `lake env lean tests/AllAxioms.lean`.
Select declarations by their *defining module*, including auxiliaries and
declarations outside the project namespace. Check every declaration, so a
new axiom cannot escape detection merely because it is unused. Lean 4.37
caches the exported axiom dependencies in the imported module data.
-/

open Lean

run_elab do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut names : NameSet := {}
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  let mut hidden : Nat := 0
  let mut failures : Nat := 0
  let mut examples : Array String := #[]
  for mod in env.header.modules, data in env.header.moduleData do
    unless (`SHGH36).isPrefixOf mod.module do continue
    unless mod.hasData && mod.importAll do
      throwError "Missing private module data for {mod.module}"
    modules := modules + 1
    for ci in data.constants do
      -- A generated equational theorem can live in more than one module.
      -- Only identify copies if the declaration bodies coincide as well.
      unless env.find? ci.name == some ci do
        throwError "Unexpected declaration body for {ci.name} in {mod.module}"
      if ci.isUnsafe || ci.isPartial then
        throwError "Cannot audit {ci.name} in {mod.module}"
      names := names.insert ci.name
      declarations := declarations + 1
      if ci.isTheorem then theorems := theorems + 1
      if isPrivateName ci.name then hidden := hidden + 1
      let bad := (← collectAxioms ci.name).filter fun ax => !allowed.contains ax
      unless bad.isEmpty do
        failures := failures + 1
        if examples.size < 8 then
          examples := examples.push s!"{mod.module} / {ci.name} uses {bad}"
  if theorems == 0 then throwError "No SHGH36 theorems found"
  if failures > 0 then
    throwError "{failures} of {declarations} declarations use forbidden axioms.\n\
      {String.intercalate "\n" examples.toList}"
  logInfo m!"Axiom audit passed for {declarations} declarations in {modules} modules, \
    including {theorems} theorems and {hidden} private declarations. \
    The {names.toArray.size} distinct declarations use only {allowed}."
-- The public statements intended for an independent reader contain no
-- project or Tau Ceti defined constants, even in implicit arguments.
run_elab do
  let env ← getEnv
  for name in [`SHGH36.homogeneous_SHGH_explicit, `SHGH36.nagata_explicit] do
    let some ci := env.find? name | throwError "Missing theorem {name}"
    unless ci.isTheorem do throwError "Expected a theorem for {name}"
    let used := ci.type.getUsedConstants
    for c in used do
      let some idx := env.getModuleIdxFor? c | throwError "Missing origin for {c}"
      let origin := env.header.moduleNames[idx]!
      if (`SHGH36).isPrefixOf origin || (`TauCeti).isPrefixOf origin then
        throwError "Project-specific constant {c} in the type of {name}"
    logInfo m!"Checked {used.size} constants in the explicit statement of {name}."
