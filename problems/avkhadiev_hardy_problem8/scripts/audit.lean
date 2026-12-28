import problems.avkhadiev_hardy_problem8.lean.main
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open Lean Lean.Elab.Command

set_option maxHeartbeats 0 in
run_cmd do
  let owned : Array Name := #[
    `problems.avkhadiev_hardy_problem8.lean.HardyActualAnchorIndex,
    `problems.avkhadiev_hardy_problem8.lean.HardyActualEffectiveCounterexample,
    `problems.avkhadiev_hardy_problem8.lean.HardyActualMinkowski,
    `problems.avkhadiev_hardy_problem8.lean.HardyActualQHBalls,
    `problems.avkhadiev_hardy_problem8.lean.HardyActualQHOverlap,
    `problems.avkhadiev_hardy_problem8.lean.HardyActualTransport,
    `problems.avkhadiev_hardy_problem8.lean.HardyAdmissibleCutoffs,
    `problems.avkhadiev_hardy_problem8.lean.HardyAnchorGeometry,
    `problems.avkhadiev_hardy_problem8.lean.HardyAnchorNetGeometry,
    `problems.avkhadiev_hardy_problem8.lean.HardyAnchorNetLift,
    `problems.avkhadiev_hardy_problem8.lean.HardyAnchorNetRoute,
    `problems.avkhadiev_hardy_problem8.lean.HardyAnchorPacking,
    `problems.avkhadiev_hardy_problem8.lean.HardyAnnulus,
    `problems.avkhadiev_hardy_problem8.lean.HardyBoundaryCutoffExtended,
    `problems.avkhadiev_hardy_problem8.lean.HardyBranchingBounds,
    `problems.avkhadiev_hardy_problem8.lean.HardyBranchingCertificate,
    `problems.avkhadiev_hardy_problem8.lean.HardyConvexTravel,
    `problems.avkhadiev_hardy_problem8.lean.HardyCutoff,
    `problems.avkhadiev_hardy_problem8.lean.HardyCutoffLimit,
    `problems.avkhadiev_hardy_problem8.lean.HardyDiskArea,
    `problems.avkhadiev_hardy_problem8.lean.HardyEffectiveFinal,
    `problems.avkhadiev_hardy_problem8.lean.HardyEffectiveGlobalCombine,
    `problems.avkhadiev_hardy_problem8.lean.HardyEffectiveLocalConstant,
    `problems.avkhadiev_hardy_problem8.lean.HardyEffectivePathData,
    `problems.avkhadiev_hardy_problem8.lean.HardyEffectivePathDataSupport,
    `problems.avkhadiev_hardy_problem8.lean.HardyEffectiveSourceConclusion,
    `problems.avkhadiev_hardy_problem8.lean.HardyEffectiveSourcePaths,
    `problems.avkhadiev_hardy_problem8.lean.HardyEffectiveSourceTests,
    `problems.avkhadiev_hardy_problem8.lean.HardyEffectiveSourceWeights,
    `problems.avkhadiev_hardy_problem8.lean.HardyEffectiveTransportConstants,
    `problems.avkhadiev_hardy_problem8.lean.HardyFacetArea,
    `problems.avkhadiev_hardy_problem8.lean.HardyFacetGrid,
    `problems.avkhadiev_hardy_problem8.lean.HardyFacetPartition,
    `problems.avkhadiev_hardy_problem8.lean.HardyFixedGrid,
    `problems.avkhadiev_hardy_problem8.lean.HardyGlobalAssembly,
    `problems.avkhadiev_hardy_problem8.lean.HardyGlobalOperatorNorm,
    `problems.avkhadiev_hardy_problem8.lean.HardyGlobalPathComplete,
    `problems.avkhadiev_hardy_problem8.lean.HardyGlobalPathLift,
    `problems.avkhadiev_hardy_problem8.lean.HardyGlobalPathNorm,
    `problems.avkhadiev_hardy_problem8.lean.HardyIFS,
    `problems.avkhadiev_hardy_problem8.lean.HardyIFSAttractor,
    `problems.avkhadiev_hardy_problem8.lean.HardyLatticeSampling,
    `problems.avkhadiev_hardy_problem8.lean.HardyLiteralPathLift,
    `problems.avkhadiev_hardy_problem8.lean.HardyLiteralPaths,
    `problems.avkhadiev_hardy_problem8.lean.HardyLpBridge,
    `problems.avkhadiev_hardy_problem8.lean.HardyMain,
    `problems.avkhadiev_hardy_problem8.lean.HardyMainPrelude,
    `problems.avkhadiev_hardy_problem8.lean.HardyMass,
    `problems.avkhadiev_hardy_problem8.lean.HardyMollifier,
    `problems.avkhadiev_hardy_problem8.lean.HardyMollifierDCT,
    `problems.avkhadiev_hardy_problem8.lean.HardyMovingAverage,
    `problems.avkhadiev_hardy_problem8.lean.HardyMovingBall,
    `problems.avkhadiev_hardy_problem8.lean.HardyMovingPath,
    `problems.avkhadiev_hardy_problem8.lean.HardyMovingPathC1,
    `problems.avkhadiev_hardy_problem8.lean.HardyObstacleDetour,
    `problems.avkhadiev_hardy_problem8.lean.HardyPartialPolyCost,
    `problems.avkhadiev_hardy_problem8.lean.HardyPeriodicAttractor,
    `problems.avkhadiev_hardy_problem8.lean.HardyPolyCostTransport,
    `problems.avkhadiev_hardy_problem8.lean.HardyProfile,
    `problems.avkhadiev_hardy_problem8.lean.HardyQHPath,
    `problems.avkhadiev_hardy_problem8.lean.HardyQuantitativeDetour,
    `problems.avkhadiev_hardy_problem8.lean.HardyQuantitativeOverlap,
    `problems.avkhadiev_hardy_problem8.lean.HardyQuotient,
    `problems.avkhadiev_hardy_problem8.lean.HardyRadialCutoff,
    `problems.avkhadiev_hardy_problem8.lean.HardyRadialMassGradient,
    `problems.avkhadiev_hardy_problem8.lean.HardyRetainedPrisms,
    `problems.avkhadiev_hardy_problem8.lean.HardySegmentPathWitness,
    `problems.avkhadiev_hardy_problem8.lean.HardySegmentTravel,
    `problems.avkhadiev_hardy_problem8.lean.HardySmoothAdmissibility,
    `problems.avkhadiev_hardy_problem8.lean.HardySmoothingError,
    `problems.avkhadiev_hardy_problem8.lean.HardySmoothingNorm,
    `problems.avkhadiev_hardy_problem8.lean.HardySourceCrosswalk,
    `problems.avkhadiev_hardy_problem8.lean.HardySphereCertificate,
    `problems.avkhadiev_hardy_problem8.lean.HardySphereNormals,
    `problems.avkhadiev_hardy_problem8.lean.HardySphereTravel,
    `problems.avkhadiev_hardy_problem8.lean.HardySphericalGraph,
    `problems.avkhadiev_hardy_problem8.lean.HardySphericalGraphArea,
    `problems.avkhadiev_hardy_problem8.lean.HardyStripArea,
    `problems.avkhadiev_hardy_problem8.lean.HardyTemplateStrips,
    `problems.avkhadiev_hardy_problem8.lean.HardyTemplateTravel,
    `problems.avkhadiev_hardy_problem8.lean.HardyTestBridge,
    `problems.avkhadiev_hardy_problem8.lean.HardyWeightedOperator,
    `problems.avkhadiev_hardy_problem8.lean.main
  ]
  let env ← getEnv
  let mut checked : Nat := 0
  let mut theoremCount : Nat := 0
  let mut found : Std.HashSet Name := {}
  let mut byModule : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx]!
      if owned.contains m then
        let ax ← Lean.collectAxioms n
        for a in ax do
          unless [`propext,`Classical.choice,`Quot.sound].contains a do
            throwError "Unexpected axiom {a} in {n} of {m}"
        if ci.isUnsafe then
          throwError "Unexpected unsafe declaration {n} of {m}"
        match ci with
        | .thmInfo _ => theoremCount := theoremCount+1
        | _ => pure ()
        found := found.insert m
        byModule := byModule.insert m ((byModule.getD m 0)+1)
        checked := checked + 1
  unless found.size = owned.size do
    throwError "Only {found.size} modules audited, expected {owned.size}"
  for m in owned do
    logInfo m!"{m}: {byModule.getD m 0} declarations"
  logInfo m!"Audited all {checked} owned declarations ({theoremCount} theorem declarations) across {found.size} local modules (three standard axioms only; no unsafe declarations)."
