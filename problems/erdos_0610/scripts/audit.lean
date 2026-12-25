import problems.erdos_0610.lean.main
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open Lean Lean.Elab.Command

run_cmd do
  let owned : Array Name := #[`problems.erdos_0610.lean.main, `problems.erdos_0610.lean.Arithmetic, `problems.erdos_0610.lean.Definitions, `problems.erdos_0610.lean.Global, `problems.erdos_0610.lean.GlobalBase, `problems.erdos_0610.lean.GlobalFinal, `problems.erdos_0610.lean.Greedy, `problems.erdos_0610.lean.Local, `problems.erdos_0610.lean.LocalCover, `problems.erdos_0610.lean.LocalMass, `problems.erdos_0610.lean.Profiles, `problems.erdos_0610.lean.WeightProfiles, `problems.erdos_0610.lean.WeightedCounting]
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
