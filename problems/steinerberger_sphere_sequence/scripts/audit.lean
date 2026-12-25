import problems.steinerberger_sphere_sequence.lean.main
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open Lean Lean.Elab.Command

run_cmd do
  let owned : Array Name := #[`problems.steinerberger_sphere_sequence.lean.ActualBlock, `problems.steinerberger_sphere_sequence.lean.BlockCount, `problems.steinerberger_sphere_sequence.lean.CellInteraction, `problems.steinerberger_sphere_sequence.lean.CellReflection, `problems.steinerberger_sphere_sequence.lean.ChartBridge, `problems.steinerberger_sphere_sequence.lean.ChartCellBound, `problems.steinerberger_sphere_sequence.lean.ChartPointwise, `problems.steinerberger_sphere_sequence.lean.ChartSeparation, `problems.steinerberger_sphere_sequence.lean.ConeChart, `problems.steinerberger_sphere_sequence.lean.CubeArea, `problems.steinerberger_sphere_sequence.lean.CubeCDF, `problems.steinerberger_sphere_sequence.lean.CubeCharts, `problems.steinerberger_sphere_sequence.lean.CubeDerivative, `problems.steinerberger_sphere_sequence.lean.DyadicSequence, `problems.steinerberger_sphere_sequence.lean.EmpiricalMixture, `problems.steinerberger_sphere_sequence.lean.EnergySum, `problems.steinerberger_sphere_sequence.lean.FaceSeparation, `problems.steinerberger_sphere_sequence.lean.FiniteDifference, `problems.steinerberger_sphere_sequence.lean.GridCells, `problems.steinerberger_sphere_sequence.lean.GridDigital, `problems.steinerberger_sphere_sequence.lean.GridReflection, `problems.steinerberger_sphere_sequence.lean.Headline, `problems.steinerberger_sphere_sequence.lean.IntervalEnergy, `problems.steinerberger_sphere_sequence.lean.PairScaling, `problems.steinerberger_sphere_sequence.lean.PowerFiniteDifference, `problems.steinerberger_sphere_sequence.lean.Prefix, `problems.steinerberger_sphere_sequence.lean.PrefixLattice, `problems.steinerberger_sphere_sequence.lean.QuasiUniform, `problems.steinerberger_sphere_sequence.lean.SphereCells, `problems.steinerberger_sphere_sequence.lean.SphereCellsCore, `problems.steinerberger_sphere_sequence.lean.SphereDigital, `problems.steinerberger_sphere_sequence.lean.SpherePowerEnergy, `problems.steinerberger_sphere_sequence.lean.SpherePowerNegative, `problems.steinerberger_sphere_sequence.lean.SymmetricPair, `problems.steinerberger_sphere_sequence.lean.main]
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
