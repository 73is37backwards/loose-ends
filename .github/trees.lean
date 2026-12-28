import Lean
open Lean
/-- each constant of the modules given, with all the constants of `problems` that its type and its proof use -/
unsafe def main (a : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (a.toArray.map fun m => { module := m.toName, importAll := true }) {} (trustLevel := 0)
  let mine : Name → Bool := fun n => match env.getModuleIdxFor? n with
    | some i => (`problems).isPrefixOf env.header.moduleNames[i]! | none => false
  for (n, c) in env.constants.map₁.toList do
    if mine n then
      let v := match c with | .thmInfo t => some t.value | .defnInfo d => some d.value | .opaqueInfo o => some o.value | _ => none
      let used := (c.type.getUsedConstants ++ (v.map (·.getUsedConstants)).getD #[]).filter mine
      let k := match c with | .thmInfo _ => "t" | .defnInfo _ => "d" | .axiomInfo _ => "a" | _ => "o"
      IO.println s!"{k}{if v.isSome then "" else "!"}\t{n}\t{env.header.moduleNames[(env.getModuleIdxFor? n).get!]!}\t{" ".intercalate (used.toList.eraseDups.map toString)}"
