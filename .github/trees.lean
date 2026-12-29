import Lean

open Lean

private def owned (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`problems).isPrefixOf env.header.moduleNames[i]!
  | none => false

private def proofValue : ConstantInfo → Option Expr
  | .thmInfo t => some t.value
  | .defnInfo d => some d.value
  | .opaqueInfo o => some o.value
  | _ => none

private def kind : ConstantInfo → String
  | .thmInfo _ => "t"
  | .defnInfo _ => "d"
  | .axiomInfo _ => "a"
  | _ => "o"

private def position (p : Position) : Json :=
  Json.arr #[toJson p.line, toJson p.column]

private def record (n mod : Name) (k : String) (used : List Name) : CoreM Json := do
  let loc ← findDeclarationRanges? n
  let range := loc.map fun r => #[position r.range.pos, position r.range.endPos]
  let ax ← collectAxioms n
  return Json.mkObj [
    ("module", toJson mod.toString),
    ("name", toJson n.toString),
    ("kind", toJson k),
    ("range", toJson range),
    ("uses", toJson <| (used.map toString).mergeSort),
    ("axioms", toJson <| (ax.toList.map toString).mergeSort)
  ]

/-- TSV remains the original comparison format. JSON lines also carry the
    compiler's declaration ranges and transitive axiom data. -/
unsafe def main (a : List String) : IO Unit := do
  let json := a.head? == some "--jsonl"
  let mods := if json then a.drop 1 else a
  if mods.isEmpty then throw <| IO.userError "expected at least one Lean module"
  initSearchPath (← findSysroot)
  if json then enableInitializersExecution
  let env ← importModules (mods.toArray.map fun m => {module := m.toName, importAll := true})
    {} (trustLevel := 0) (loadExts := json)
  let requested := mods.map String.toName
  for (n, c) in env.constants.map₁.toList do
    if owned env n then
      let modName := env.header.moduleNames[(env.getModuleIdxFor? n).get!]!
      -- Only the explicit importAll run is responsible for a module.
      if json && !requested.contains modName then continue
      let v := proofValue c
      let deps := c.type.getUsedConstants ++ (v.map (·.getUsedConstants)).getD #[]
      let used := (deps.filter (owned env)).toList.eraseDups
      if json then
        let row ← (record n modName (kind c) used).toIO'
          {fileName := "<proof graph>", fileMap := default} {env}
        IO.println row.compress
      else
        let k := kind c ++ (if v.isSome then "" else "!")
        IO.println s!"{k}\t{n}\t{modName}\t{" ".intercalate (used.map toString)}"
