module
public import problems.moreira_versteegen_sumset_growth.lean.RichCubeCorrelation
public import problems.moreira_versteegen_sumset_growth.lean.PhaseReturns

@[expose] public section

namespace MoreiraVersteegenGrowth
open Finset Set Filter Topology MeasureTheory Metric

/-- The proved rich-phase-return theorem of the actual cube datum, applied to
its equal face marginals with the fixed phase difference from (6). -/
theorem richPhaseReturns_of_datum {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {T : ℤ → X → X} {μ : Measure X} {a : X} {h : ℕ → ℕ} {m : ℕ}
    (d : RichCubeDatum T μ a h m) (hh : ∀ n, 1 ≤ h n)
    (hT : ∀ t, Continuous (T t)) (hadd : ∀ s t x, T (s+t) x = T s (T t x))
    (hzero : ∀ x, T 0 x = x) (rel : CubeRelativeInputs T d.mass)
    (corr : CubeCorrelationInputs rel)
    (inputsW : ErgodicInputs (Cube X m))
    (inputsGraph : ∀ i : Fin m, ErgodicInputs (Cube X m × (rel.faces i).group)) :
    RichPhaseReturns rel h d.w := by
  classical
  intro i V O hV hwV hO h0O
  let s := rel.faces i
  let _ : IsProbabilityMeasure d.mass := d.prob
  let _ : IsProbabilityMeasure (d.mass.map (cubeUpper i)) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_cubeUpper i).measurable.aemeasurable).2 inferInstance
  let μp : ProbabilityMeasure (Cube X m) := ⟨d.mass, inferInstance⟩
  let νp : ProbabilityMeasure (CubeFace X m i) := ⟨d.mass.map (cubeUpper i), inferInstance⟩
  exact rich_phase_returns_with_offset inputsW (inputsGraph i)
    (cubeAction T) (faceAction T)
    (fun t => continuous_cubeAction T t (hT t))
    (fun s t x => funext (fun Z => hadd s t (x Z)))
    (fun x => funext (fun Z => hzero (x Z)))
    s.rotation μp νp d.ergodic
    (cubeLower i) (cubeUpper i) (continuous_cubeLower i) (continuous_cubeUpper i)
    (fun _ _ => rfl) (fun _ _ => rfl) (d.face i) rfl
    s.iota s.iota_meas (corr.equiv i 1)
    (faceOffset rel i) (face_phase_difference rel i)
    d.w (fun n => Nat.succ_le_iff.mp (hh n)) d.rich d.generic (d.upperSupport i)
    s.graph_support V hV hwV O hO h0O

/-- End-to-end quantitative Claim B. No rich-return predicate is assumed:
both rebasing and phase-frequency selection are proved, and the only analytic
inputs are the classical ergodic facts and the explicitly stated ordinary
Li–Su factor and correlation data. -/
theorem ballClaimB_of_datum {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {T : ℤ → X → X} {μ : Measure X} {a : X} {h : ℕ → ℕ} {m : ℕ}
    (d : RichCubeDatum T μ a h m) (hh : ∀ n, 1 ≤ h n)
    (hT : ∀ t, Continuous (T t)) (hadd : ∀ s t x, T (s+t) x = T s (T t x))
    (hzero : ∀ x, T 0 x = x) (rel : CubeRelativeInputs T d.mass)
    (corr : CubeCorrelationInputs rel)
    (inputsW : ErgodicInputs (Cube X m))
    (inputsGraph : ∀ i : Fin m, ErgodicInputs (Cube X m × (rel.faces i).group)) :
    BallClaimB h T d.mass d.w := by
  let _ : IsProbabilityMeasure d.mass := d.prob
  exact ballClaimB_of_phase_returns hT rel corr h hh d.w
    (richPhaseReturns_of_datum d hh hT hadd hzero rel corr inputsW inputsGraph)

#print axioms richPhaseReturns_of_datum
#print axioms ballClaimB_of_datum

end MoreiraVersteegenGrowth
