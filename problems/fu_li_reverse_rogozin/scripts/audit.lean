import problems.fu_li_reverse_rogozin.lean.main
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open Lean Lean.Elab.Command

run_cmd do
  let owned : Array Name := #[`problems.fu_li_reverse_rogozin.lean.ALCDF, `problems.fu_li_reverse_rogozin.lean.ALLogConcave, `problems.fu_li_reverse_rogozin.lean.ActualLevelModel, `problems.fu_li_reverse_rogozin.lean.AlignmentLaw, `problems.fu_li_reverse_rogozin.lean.Assembly, `problems.fu_li_reverse_rogozin.lean.AsymLaplace, `problems.fu_li_reverse_rogozin.lean.BoundLC, `problems.fu_li_reverse_rogozin.lean.Closure, `problems.fu_li_reverse_rogozin.lean.CommonRatio, `problems.fu_li_reverse_rogozin.lean.DensityDomination, `problems.fu_li_reverse_rogozin.lean.DensityDominationLC, `problems.fu_li_reverse_rogozin.lean.EndpointKernel, `problems.fu_li_reverse_rogozin.lean.EndpointLevel, `problems.fu_li_reverse_rogozin.lean.EndpointLists, `problems.fu_li_reverse_rogozin.lean.EndpointSplit, `problems.fu_li_reverse_rogozin.lean.EndpointTail, `problems.fu_li_reverse_rogozin.lean.EndpointTransfer, `problems.fu_li_reverse_rogozin.lean.EqualPeak, `problems.fu_li_reverse_rogozin.lean.ExactMatching, `problems.fu_li_reverse_rogozin.lean.ExponentialConvolution, `problems.fu_li_reverse_rogozin.lean.ExponentialGroups, `problems.fu_li_reverse_rogozin.lean.GammaConvolution, `problems.fu_li_reverse_rogozin.lean.GammaPeak, `problems.fu_li_reverse_rogozin.lean.GammaSplit, `problems.fu_li_reverse_rogozin.lean.GeneralIid, `problems.fu_li_reverse_rogozin.lean.GeneralLists, `problems.fu_li_reverse_rogozin.lean.Hazard, `problems.fu_li_reverse_rogozin.lean.HeterogeneousMain, `problems.fu_li_reverse_rogozin.lean.HypoCenters, `problems.fu_li_reverse_rogozin.lean.HypoCurvature, `problems.fu_li_reverse_rogozin.lean.HypoDensity, `problems.fu_li_reverse_rogozin.lean.HypoLaw, `problems.fu_li_reverse_rogozin.lean.IndependentLaw, `problems.fu_li_reverse_rogozin.lean.IndependentMain, `problems.fu_li_reverse_rogozin.lean.LCTruncate, `problems.fu_li_reverse_rogozin.lean.LayerOrientation, `problems.fu_li_reverse_rogozin.lean.LiftNoMode, `problems.fu_li_reverse_rogozin.lean.ListAssembly, `problems.fu_li_reverse_rogozin.lean.LogAffineSplit, `problems.fu_li_reverse_rogozin.lean.MassExponential, `problems.fu_li_reverse_rogozin.lean.MatchExponential, `problems.fu_li_reverse_rogozin.lean.PotentialCenters, `problems.fu_li_reverse_rogozin.lean.QuantileTransport, `problems.fu_li_reverse_rogozin.lean.ReverseRogozinMain, `problems.fu_li_reverse_rogozin.lean.RogozinCore, `problems.fu_li_reverse_rogozin.lean.ScaledLogConcave, `problems.fu_li_reverse_rogozin.lean.ScoreODE, `problems.fu_li_reverse_rogozin.lean.SingleCrossing, `problems.fu_li_reverse_rogozin.lean.SplitContinuity, `problems.fu_li_reverse_rogozin.lean.SplitPeak, `problems.fu_li_reverse_rogozin.lean.TransferMatching, `problems.fu_li_reverse_rogozin.lean.USCRepresentative, `problems.fu_li_reverse_rogozin.lean.WeightedSplit, `problems.fu_li_reverse_rogozin.lean.Weights]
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
