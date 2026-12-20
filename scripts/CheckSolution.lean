module

import Lean.Replay
import Lean.Util.Sorry

/-!
# Local kernel check of the independent statement

Run with `lake env lean --run scripts/CheckSolution.lean` after `lake build`.
Replay the Challenge over Mathlib, retaining only the type of the advertised theorem.
Replay Solution using the Challenge definitions for all shared names. The kernel
must accept the proof with these definitions and the independent theorem type.
-/

open Lean

private def target := `Anderson4D.theorem11

private def readFullData (mod : Name) : IO ModuleData := do
  let path ← findOLean mod
  let paths := if ← (OLeanLevel.private.adjustFileName path).pathExists then
      #[path, OLeanLevel.server.adjustFileName path, OLeanLevel.private.adjustFileName path]
    else #[path]
  let some (data, _) := (← readModuleDataParts paths).back?
    | throw <| IO.userError s!"Missing module data for {mod}"
  return data

private def collectProject : IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := [`Solution]
  let mut seen : NameSet := {}
  let mut project := {}
  while let mod :: rest := todo do
    todo := rest
    if seen.contains mod then continue
    seen := seen.insert mod
    let data ← readFullData mod
    for dep in data.imports do
      if dep.module == `Challenge then
        throw <| IO.userError s!"Unexpected import {dep.module} in {mod}"
      if (`Anderson4D).isPrefixOf dep.module || (`Solution).isPrefixOf dep.module then
        todo := dep.module :: todo
    for c in data.constants do project := project.insert c.name c
  return project

-- The kernel can accept definitionally equal terms with different names or bodies.
-- Lake also compares the declarations reachable from the target type structurally.
private def checkStatement (project challenge : Std.HashMap Name ConstantInfo)
    (type : Expr) : IO Unit := do
  let mut pending := type.getUsedConstantsAsSet.toList
  let mut seen : NameSet := {}
  let mut count := 0
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    -- Both files use the same trusted Lean and Mathlib environment.
    if !project.contains name && !challenge.contains name then continue
    let some c := project[name]? | throw <| IO.userError s!"Missing in Solution: {name}"
    let some d := challenge[name]? | throw <| IO.userError s!"Missing in Challenge: {name}"
    unless c == d do throw <| IO.userError s!"Statement dependency differs: {name}"
    count := count + 1
    pending := c.getUsedConstantsAsSet.toList ++ pending
    match c with
    | .inductInfo i => pending := i.all ++ pending
    | .ctorInfo i => pending := i.induct :: pending
    | .recInfo i =>
      for rule in i.rules do
        pending := rule.ctor :: rule.rhs.getUsedConstantsAsSet.toList ++ pending
    | _ => pure ()
  IO.println s!"Matched {count} statement dependencies structurally"

private def readChallenge (project : Std.HashMap Name ConstantInfo) : IO (Environment × Expr) := do
  let data ← readFullData `Challenge
  for dep in data.imports do
    unless dep.module == `Init || dep.module == `Mathlib do
      throw <| IO.userError s!"Unexpected import {dep.module} in Challenge"
  let mut declarations := {}
  let mut statement := none
  for c in data.constants do
    if c matches .axiomInfo _ then throw <| IO.userError s!"Unexpected declaration {c.name}"
    if c.type.hasSorry then throw <| IO.userError s!"Incomplete type of {c.name}"
    if c.name == target then
      let .thmInfo t := c | throw <| IO.userError s!"Expected theorem {target}"
      unless t.levelParams.isEmpty do throw <| IO.userError "Unexpected universe parameters"
      statement := some t.type
      continue
    if (c.value? true).any Expr.hasSorry then
      throw <| IO.userError s!"Incomplete Challenge declaration {c.name}"
    declarations := declarations.insert c.name c
  let some type := statement | throw <| IO.userError s!"Missing Challenge theorem {target}"
  checkStatement project declarations type
  let mathlib ← importModules #[{ module := `Mathlib }] {}
  IO.println s!"Replaying {declarations.size} Challenge declarations without {target}"
  let base := Environment.ofKernelEnv (← mathlib.toKernelEnv.replay declarations)
  return (base, type)

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project ← collectProject
  let (base, statement) ← readChallenge project
  let some (.thmInfo proof) := project[target]?
    | throw <| IO.userError "Missing Solution theorem"
  unless proof.levelParams.isEmpty && proof.type == statement do
    throw <| IO.userError "Solution type differs from the Challenge proposition"
  if proof.value.hasSorry then throw <| IO.userError "Incomplete Solution proof"
  let mut pending := proof.value.getUsedConstantsAsSet.toList ++ proof.type.getUsedConstantsAsSet.toList
  let mut shared : NameSet := {}
  let mut needed : Std.HashMap Name ConstantInfo := {}
  while let name :: rest := pending do
    pending := rest
    if needed.contains name || shared.contains name then continue
    let some c := project[name]? | do
      unless base.contains name do throw <| IO.userError s!"Missing {name}"
      continue
    if c.isUnsafe || c.isPartial || c matches .axiomInfo _ then
      throw <| IO.userError s!"Unexpected declaration {name}"
    if c.type.hasSorry || (c.value? true).any Expr.hasSorry then
      throw <| IO.userError s!"Incomplete project declaration {name}"
    if base.contains name then shared := shared.insert name
    else needed := needed.insert name c
    for n in c.getUsedConstantsAsSet do pending := n :: pending
    if let .inductInfo info := c then pending := info.all ++ pending
  IO.println s!"Replaying {needed.size} project declarations over Challenge"
  let checked ← base.toKernelEnv.replay needed
  let env := Environment.ofKernelEnv checked
  for n in shared do
    let some c := project[n]? | throw <| IO.userError s!"Missing project declaration {n}"
    let some d := base.find? n | throw <| IO.userError s!"Missing Challenge declaration {n}"
    unless Kernel.isDefEqGuarded env {} c.type d.type do
      throw <| IO.userError s!"Type mismatch for {n}"
    if let .defnInfo a := c then
      let .defnInfo b := d | throw <| IO.userError s!"Expected definition {n}"
      unless Kernel.isDefEqGuarded env {} a.value b.value do
        throw <| IO.userError s!"Body mismatch for {n}"
  IO.println s!"Checked {shared.size} shared declarations"
  let result := Declaration.thmDecl {
    name := target, levelParams := [], type := statement, value := proof.value }
  match checked.addDeclCore 0 0 result none with
  | .ok _ => IO.println s!"Kernel accepted the Solution proof of {target} over Challenge"
  | .error ex => throw <| IO.userError (← ex.toMessageData {} |>.toString)
