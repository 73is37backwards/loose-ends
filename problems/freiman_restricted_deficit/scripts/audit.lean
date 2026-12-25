import problems.freiman_restricted_deficit.lean.main
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open Lean Lean.Elab.Command

run_cmd do
  let owned : Array Name := #[`problems.freiman_restricted_deficit.lean.BoxConstruction, `problems.freiman_restricted_deficit.lean.BoxReal, `problems.freiman_restricted_deficit.lean.CeilLog, `problems.freiman_restricted_deficit.lean.Headline, `problems.freiman_restricted_deficit.lean.ManyShifts, `problems.freiman_restricted_deficit.lean.ParityRelations, `problems.freiman_restricted_deficit.lean.PopularBox, `problems.freiman_restricted_deficit.lean.PopularDiff, `problems.freiman_restricted_deficit.lean.PopularInterval, `problems.freiman_restricted_deficit.lean.PopularMain, `problems.freiman_restricted_deficit.lean.PopularPadding, `problems.freiman_restricted_deficit.lean.PopularTie, `problems.freiman_restricted_deficit.lean.ReflectionDefects, `problems.freiman_restricted_deficit.lean.Upper, `problems.freiman_restricted_deficit.lean.UpperArithmetic, `problems.freiman_restricted_deficit.lean.UpperAssembly, `problems.freiman_restricted_deficit.lean.UpperReal, `problems.freiman_restricted_deficit.lean.main]
  let env ← getEnv
  let mut checked : Nat := 0
  let mut found : Std.HashSet Name := {}
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx]!
      if owned.contains m then
        let ax ← Lean.collectAxioms n
        for a in ax do
          unless [`propext,`Classical.choice,`Quot.sound].contains a do
            throwError "Unexpected axiom {a} in {n} of {m}"
        found := found.insert m
        checked := checked + 1
  unless found.size = owned.size do
    throwError "Only {found.size} modules audited, expected {owned.size}"
  logInfo m!"Audited all {checked} owned declarations across {found.size} local modules (three standard axioms only)."
