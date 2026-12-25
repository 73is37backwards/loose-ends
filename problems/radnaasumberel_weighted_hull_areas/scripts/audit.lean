import problems.radnaasumberel_weighted_hull_areas.lean.main
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open Lean Lean.Elab.Command

run_cmd do
  let owned : Array Name := #[`problems.radnaasumberel_weighted_hull_areas.lean.AllK, `problems.radnaasumberel_weighted_hull_areas.lean.Balance, `problems.radnaasumberel_weighted_hull_areas.lean.BalancedCluster, `problems.radnaasumberel_weighted_hull_areas.lean.ConvexOrder, `problems.radnaasumberel_weighted_hull_areas.lean.ExtremeCoordinates, `problems.radnaasumberel_weighted_hull_areas.lean.GeneralReduction, `problems.radnaasumberel_weighted_hull_areas.lean.GeometryStep, `problems.radnaasumberel_weighted_hull_areas.lean.Headline, `problems.radnaasumberel_weighted_hull_areas.lean.HitBalance, `problems.radnaasumberel_weighted_hull_areas.lean.HitCount, `problems.radnaasumberel_weighted_hull_areas.lean.HullConvex, `problems.radnaasumberel_weighted_hull_areas.lean.HullConvexGeneral, `problems.radnaasumberel_weighted_hull_areas.lean.LabelArea, `problems.radnaasumberel_weighted_hull_areas.lean.LabelBase, `problems.radnaasumberel_weighted_hull_areas.lean.LabelBound, `problems.radnaasumberel_weighted_hull_areas.lean.LabelReduction, `problems.radnaasumberel_weighted_hull_areas.lean.NormalizedSlide, `problems.radnaasumberel_weighted_hull_areas.lean.SlideEndpoint, `problems.radnaasumberel_weighted_hull_areas.lean.StrictApprox, `problems.radnaasumberel_weighted_hull_areas.lean.StrictApproxGeometry, `problems.radnaasumberel_weighted_hull_areas.lean.SubsetApprox, `problems.radnaasumberel_weighted_hull_areas.lean.TriangleArea, `problems.radnaasumberel_weighted_hull_areas.lean.UnorderedBridge, `problems.radnaasumberel_weighted_hull_areas.lean.WeightedArea, `problems.radnaasumberel_weighted_hull_areas.lean.WeightedSharp, `problems.radnaasumberel_weighted_hull_areas.lean.WeightedSubsets, `problems.radnaasumberel_weighted_hull_areas.lean.main]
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
