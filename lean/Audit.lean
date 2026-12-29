import Lean.Replay
import Lean.Util.CollectAxioms

/-!
# Replay the library without importing it

Run with `lake env lean --run Audit.lean` after `lake build`. Read the local
object files as data. Load only their external dependencies and check every
local proof again with the Lean kernel.
-/

open Lean

private def keyResults := [
  `ParityPasses.tradeoff, `ParityPasses.sample_threshold,
  `ParityPasses.space_spec, `ParityPasses.necessary,
  `ParityPasses.Lower.success_bound, `ParityPasses.Krylov.all_passes,
  `ParityPasses.Ordered.probability_eq, `ParityPasses.Ordered.section25,
  `ParityPasses.Ordered.feasible_iff_graph, `ParityPasses.fix_coins,
  `ParityPasses.Lower.growth, `ParityPasses.Lower.state_bound,
  `ParityPasses.Lower.firstMass_le, `ParityPasses.Lower.interval_bound,
  `ParityPasses.Lower.idle, `ParityPasses.Lower.success_empty,
  `ParityPasses.Samples.insufficient, `ParityPasses.Krylov.one_pass,
  `ParityPasses.Krylov.solve_success, `ParityPasses.Krylov.orbit_bound,
  `ParityPasses.Krylov.decoded, `ParityPasses.Krylov.result,
  `ParityPasses.Krylov.width, `ParityPasses.Krylov.success_lower_bound,
  `ParityPasses.Estimates.state, `ParityPasses.Estimates.interval,
  `ParityPasses.Estimates.orbit, `ParityPasses.Estimates.collisions,
  `ParityPasses.Ordered.subquadratic, `ParityPasses.Examples.sample_range,
  `ParityPasses.Examples.square_root, `ParityPasses.Examples.linear,
  `ParityPasses.Examples.many_passes, `ParityPasses.Examples.collect]

/-- Only the compiler's executable copies of these four recursive definitions
are omitted. The kernel checks the definitions themselves. -/
private def recursionHelpers := [
  `ParityPasses.walk._unsafe_rec, `ParityPasses.origin._unsafe_rec,
  `ParityPasses.Lower.keep._unsafe_rec, `ParityPasses.Krylov.run._unsafe_rec]

private def checkSources (seen : NameSet) : IO Unit := do
  for path in ← System.FilePath.walkDir "ParityPasses" do
    if path.extension == some "lean" then
      unless seen.contains (← moduleNameOfFileName path none) do
        throw <| IO.userError s!"Source outside the import closure {path}"
  for mod in seen.toList do
    unless ← (modToFilePath "." mod "lean").pathExists do
      throw <| IO.userError s!"No local source for {mod}"

private def checkAxioms (env : Environment) (names : List Name) : IO Unit := do
  let (_, state) := ((names.forM CollectAxioms.collect).run env).run {}
  for name in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains name do
      throw <| IO.userError s!"Unapproved axiom {name}"
  IO.println s!"Axioms {state.axioms}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut pending := [`ParityPasses]
  let mut seen : NameSet := {}
  let mut deps : Array Import := #[]
  let mut localDecls : Std.HashMap Name ConstantInfo := {}
  let mut helpers := 0
  while !pending.isEmpty do
    let mod := pending.head!
    pending := pending.tail!
    if seen.contains mod then continue
    seen := seen.insert mod
    let (data, _) ← readModuleData (← findOLean mod)
    for dep in data.imports do
      if (`ParityPasses).isPrefixOf dep.module then
        pending := dep.module :: pending
      else if dep.module == `Init || (`Mathlib).isPrefixOf dep.module then
        unless deps.any (·.module == dep.module) do
          deps := deps.push { module := dep.module }
      else
        throw <| IO.userError s!"Unexpected import {dep.module}"
    for c in data.constants do
      if c.isUnsafe || c.isPartial then
        unless recursionHelpers.contains c.name do
          throw <| IO.userError s!"Unsafe or partial declaration {c.name}"
        helpers := helpers + 1
        continue
      if let .axiomInfo _ := c then
        throw <| IO.userError s!"Local axiom {c.name}"
      if localDecls.contains c.name then
        throw <| IO.userError s!"Duplicate declaration {c.name}"
      localDecls := localDecls.insert c.name c
  checkSources seen
  let base ← importModules deps {} (trustLevel := 0)
  for (name, _) in localDecls do
    if base.contains name then throw <| IO.userError s!"Already imported {name}"
  let env ← Environment.replay localDecls base
  for (name, _) in localDecls do
    unless env.contains name do throw <| IO.userError s!"Missing {name}"
  for name in keyResults do
    let some (.thmInfo _) := env.find? name | throw <| IO.userError s!"Missing theorem {name}"
    IO.println s!"Checked {name}"
  checkAxioms env localDecls.keys
  IO.println s!"Replayed {localDecls.size} declarations in {seen.toList.length} modules."
  IO.println s!"Excluded {helpers} compiler-generated unsafe recursion helpers."
