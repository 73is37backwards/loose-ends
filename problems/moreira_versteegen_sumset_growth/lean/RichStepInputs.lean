module
public import problems.moreira_versteegen_sumset_growth.lean.RichStepDatum
public import problems.moreira_versteegen_sumset_growth.lean.RichStepGraph
public import Mathlib.Topology.Metrizable.Basic

@[expose] public section

namespace MoreiraVersteegenGrowth
open Finset Filter MeasureTheory Topology

/-- A bundled compact group supporting a measurable Kronecker rotation.
Bundling lets different cube faces have different factors. -/
structure RotationSpace where
  carrier : Type
  [group : AddCommGroup carrier]
  [topology : TopologicalSpace carrier]
  [measurable : MeasurableSpace carrier]
  [borel : BorelSpace carrier]
  [topAdd : IsTopologicalAddGroup carrier]
  [second : SecondCountableTopology carrier]
  [hausdorff : T2Space carrier]
  [compact : CompactSpace carrier]
  [metrizable : TopologicalSpace.MetrizableSpace carrier]
  [normal : NormalSpace carrier]

instance : CoeSort RotationSpace Type := ⟨RotationSpace.carrier⟩
attribute [instance] RotationSpace.group RotationSpace.topology RotationSpace.measurable
  RotationSpace.borel RotationSpace.topAdd RotationSpace.second RotationSpace.hausdorff RotationSpace.compact RotationSpace.metrizable RotationSpace.normal

/-- Ordinary Følner times as in Li–Su, independent of any growth function
or endpoint. For finite nonempty sets the one-sided loss criterion is equivalent
by `RichSequence.folner_inter`. -/
def OrdinaryFolner (F : ℕ → Finset ℤ) : Prop :=
  (∀ n, (F n).Nonempty) ∧
  ∀ t : ℤ, Tendsto (fun n => (shiftLoss (F n) t : ℝ) / (F n).card) atTop (𝓝 0)

theorem RichSequence.ordinary {h : ℕ → ℕ} {F : ℕ → Finset ℤ} {M : ℕ → ℕ}
    (hr : RichSequence h F M) : OrdinaryFolner F := ⟨hr.nonempty,hr.boundary⟩

def faceAction {X : Type*} {m : ℕ} {i : Fin m} (T : ℤ → X → X) (t : ℤ)
    (v : CubeFace X m i) : CubeFace X m i := fun Z => T t (v Z)

/-- The factor data of Li–Su Lemma 2.14 for the two equal face marginals,
plus their graph/joint-support Lemmas 2.17/2.19. These premises are purely
qualitative: no endpoint or density-rate function is in their types. -/
structure FaceRelativeInputs {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {m : ℕ} (T : ℤ → X → X)
    (mass : Measure (Cube X m)) (K : RotationSpace) (κ : Cube X m → K)
    (α : ℤ →+ K) (J : K → Measure (Cube X m × Cube X m)) (i : Fin m) where
  group : RotationSpace
  iota : CubeFace X m i → group
  iota_meas : Measurable iota
  rotation : ℤ →+ group
  factor : K →+ group
  factor_cont : Continuous factor
  rotation_factor : ∀ t, factor (α t) = rotation t
  phaseUpper : group
  phaseLower : group
  upper_ae : ∀ᵐ x ∂mass, iota (cubeUpper i x) = factor (κ x) + phaseUpper
  lower_ae : ∀ᵐ x ∂mass, iota (cubeLower i x) = factor (κ x) + phaseLower
  Jface : group → Measure (CubeFace X m i × CubeFace X m i)
  upper_map : ∀ s, (J s).map (facePairMap (cubeUpper i)) = Jface (factor s)
  lower_map : ∀ s, (J s).map (facePairMap (cubeLower i)) = Jface (factor s)
  graph_support : ∀ (F : ℕ → Finset ℤ), OrdinaryFolner F →
    ∀ p : CubeFace X m i × group,
      Generic (phaseAction (faceAction T) rotation) p F (phaseGraph (mass.map (cubeUpper i)) iota) →
      p.1 ∈ (mass.map (cubeUpper i)).support → p ∈ (phaseGraph (mass.map (cubeUpper i)) iota).support
  joint_support : ∀ p : CubeFace X m i × group,
    p ∈ (phaseGraph (mass.map (cubeUpper i)) iota).support →
    ∀ᵐ q ∂phaseGraph (mass.map (cubeUpper i)) iota, (p.1,q.1) ∈ (Jface (q.2-p.2)).support

/-- Li–Su Lemmas 2.13–2.15 (relative products and generic-pairs subsequence)
and the Kronecker factor data. The generic-pairs clause is explicitly a
subsequence of its supplied ordinary Følner sequence, not a new unrelated
sequence. The graph extension has continuous factor projection, as in Step 1
of Proposition 2.23. All inputs are independent of richness. -/
structure CubeRelativeInputs {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {m : ℕ} (T : ℤ → X → X)
    (mass : Measure (Cube X m)) where
  group : RotationSpace
  kappa : Cube X m → group
  kappa_meas : Measurable kappa
  rotation : ℤ →+ group
  kappa_equiv : ∀ t, ∀ᵐ x ∂mass, kappa (cubeAction T t x) = kappa x + rotation t
  haar : Measure group
  haar_prob : IsProbabilityMeasure haar
  kappa_map : mass.map kappa = haar
  haar_shift : ∀ d : group, haar.map (fun x => x-d) = haar
  J : group → Measure (Cube X m × Cube X m)
  Jprob : ∀ s, IsProbabilityMeasure (J s)
  Jmarg : ∀ s, (J s).map Prod.fst = mass ∧ (J s).map Prod.snd = mass
  Jerg : ∀ᵐ s ∂haar, Ergodic (pairAction (cubeAction T) 1) (J s)
  Jhat : group → Measure ((Cube X m × group) × (Cube X m × group))
  Jhat_project : ∀ s, (Jhat s).map (facePairMap Prod.fst) = J s
  generic_pairs : ∀ (F : ℕ → Finset ℤ), OrdinaryFolner F →
    ∀ p : Cube X m × group,
      Generic (phaseAction (cubeAction T) rotation) p F (phaseGraph mass kappa) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ᵐ q ∂phaseGraph mass kappa,
          Generic (pairAction (phaseAction (cubeAction T) rotation)) (p,q) (F ∘ σ) (Jhat (q.2-p.2))
  faces : ∀ i : Fin m, FaceRelativeInputs T mass group kappa rotation J i

end MoreiraVersteegenGrowth
