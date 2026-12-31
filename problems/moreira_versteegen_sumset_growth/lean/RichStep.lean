module
public import problems.moreira_versteegen_sumset_growth.lean.RichStepInputs
public import problems.moreira_versteegen_sumset_growth.lean.PhaseRebase

@[expose] public section

namespace MoreiraVersteegenGrowth
open Finset Filter MeasureTheory Topology

set_option maxHeartbeats 1500000 in
/-- The actual Steps 2–4 of Li–Su Proposition 2.23 after the rich rebase.
The generic-pairs result is used on the rebased ordinary Følner sequence;
its one common subsequence keeps exactly the rebased prefix endpoints. -/
theorem cube_datum_step_rebased {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {T : ℤ → X → X}
    {μ : Measure X} {a : X} {h : ℕ → ℕ} {m : ℕ}
    (d : RichCubeDatum T μ a h m) (hT : ∀ t, Continuous (T t))
    (rel : CubeRelativeInputs T d.mass) (G : ℕ → Finset ℤ) (N : ℕ → ℕ)
    (hr : RichSequence h G N) (z : rel.group)
    (hg : Generic (phaseAction (cubeAction T) rel.rotation) (d.w,z) G
      (phaseGraph d.mass rel.kappa)) :
    Nonempty (RichCubeDatum T μ a h (m+1)) := by
  obtain ⟨σ,hσ,hpair⟩ := rel.generic_pairs G hr.ordinary (d.w,z) hg
  let J := fun x => rel.J (rel.kappa x - z)
  have hJerg : ∀ᵐ x ∂d.mass, Ergodic (pairAction (cubeAction T) 1) (J x) := by
    have hmap : d.mass.map (fun x => rel.kappa x-z) = rel.haar := by
      have hm : Measurable (fun x : rel.group => x-z) := (continuous_id.sub continuous_const).measurable
      rw [show (fun x => rel.kappa x-z) = (fun x => x-z) ∘ rel.kappa from rfl,
        ← Measure.map_map hm rel.kappa_meas, rel.kappa_map, rel.haar_shift]
    exact ae_of_ae_map (rel.kappa_meas.sub_const z).aemeasurable (hmap.symm ▸ rel.Jerg)
  have hJgen : ∀ᵐ x ∂d.mass, Generic (pairAction (cubeAction T)) (d.w,x) (G ∘ σ) (J x) := by
    have hpull := ae_of_ae_map (measurable_id.prodMk rel.kappa_meas).aemeasurable hpair
    filter_upwards [hpull] with x hx
    let p : (Cube X m × rel.group) × (Cube X m × rel.group) → Cube X m × Cube X m := facePairMap Prod.fst
    have hp : Continuous p := continuous_facePairMap _ continuous_fst
    have he : ∀ t y, p (pairAction (phaseAction (cubeAction T) rel.rotation) t y) =
        pairAction (cubeAction T) t (p y) := fun _ _ => rfl
    have hpgen := generic_map hx p hp he
    change Generic (pairAction (cubeAction T)) (d.w,x) (G ∘ σ)
      ((rel.Jhat (rel.kappa x-z)).map (facePairMap Prod.fst)) at hpgen
    rw [rel.Jhat_project] at hpgen
    exact hpgen
  have hJface (i : Fin m) (x : Cube X m) :
      (J x).map (facePairMap (cubeLower i)) = (J x).map (facePairMap (cubeUpper i)) := by
    dsimp [J]
    rw [(rel.faces i).lower_map, (rel.faces i).upper_map]
  have hJsupp (i : Fin m) : ∀ᵐ x ∂d.mass,
      (cubeUpper i d.w,cubeUpper i x) ∈ ((J x).map (facePairMap (cubeUpper i))).support := by
    let s := rel.faces i
    let ν := d.mass.map (cubeUpper i)
    have hfaceGen := graphFactor_generic (cubeAction T) (faceAction T) rel.rotation s.rotation
      d.mass ν (cubeUpper i) (continuous_cubeUpper i) rel.kappa rel.kappa_meas s.iota s.iota_meas
      s.factor s.factor_cont s.phaseUpper rfl s.upper_ae (fun _ _ => rfl) s.rotation_factor d.w z G hg
    have hfacesupp := s.graph_support G hr.ordinary (cubeUpper i d.w, s.factor z + s.phaseUpper)
      hfaceGen (d.upperSupport i)
    exact face_joint_support d.mass ν (cubeUpper i) (continuous_cubeUpper i) rel.kappa s.iota s.iota_meas
      s.factor s.phaseUpper rfl s.upper_ae d.w z rel.J s.Jface s.upper_map (s.joint_support _ hfacesupp)
  exact cube_datum_step_pairs d hT G N σ hr hσ J (fun x => rel.Jprob _) (fun x => rel.Jmarg _)
    hJface hJerg hJgen hJsupp

/-- The full rich induction step. Rebasing is proved by ergodic selection
and does not enter the external Li–Su relative-product hypotheses. -/
theorem cube_datum_step {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] {T : ℤ → X → X}
    {μ : Measure X} {a : X} {h : ℕ → ℕ} {m : ℕ}
    (d : RichCubeDatum T μ a h m) (hT : ∀ t, Continuous (T t))
    (hadd : ∀ a b x, T (a+b) x = T a (T b x)) (hzero : ∀ x, T 0 x = x)
    (hh : ∀ n, 0 < h n) (rel : CubeRelativeInputs T d.mass)
    (inputs : UniversalErgodicInputs.{0}) : Nonempty (RichCubeDatum T μ a h (m+1)) := by
  let _ : IsProbabilityMeasure d.mass := d.prob
  let p : ProbabilityMeasure (Cube X m) := ⟨d.mass,d.prob⟩
  have hTa : ∀ (a b : ℤ) (v : Cube X m), cubeAction T (a+b) v = cubeAction T a (cubeAction T b v) := by
    intro a b v; funext Z; exact hadd a b (v Z)
  have hTz : ∀ v : Cube X m, cubeAction T 0 v = v := by
    intro v; funext Z; exact hzero (v Z)
  obtain ⟨z,σ,G,_,_,hr,hg⟩ := rich_rebase (inputs (Cube X m)) (inputs (Cube X m × rel.group))
    (cubeAction T) (fun t => continuous_cubeAction T t (hT t)) hTa hTz rel.rotation p d.ergodic
    rel.kappa rel.kappa_meas (rel.kappa_equiv 1) d.w hh d.rich d.generic
  exact cube_datum_step_rebased d hT rel G (d.M ∘ σ) hr z hg

end MoreiraVersteegenGrowth
