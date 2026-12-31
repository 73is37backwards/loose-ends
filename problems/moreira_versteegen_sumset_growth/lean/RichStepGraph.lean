module
public import problems.moreira_versteegen_sumset_growth.lean.PhaseJoining
public import problems.moreira_versteegen_sumset_growth.lean.RichStepGeometry

@[expose] public section

namespace MoreiraVersteegenGrowth
open Finset Filter MeasureTheory Topology

variable {X Y K H : Type*}
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [AddCommGroup K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [IsTopologicalAddGroup K] [SecondCountableTopology K] [T2Space K]
  [AddCommGroup H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  [IsTopologicalAddGroup H] [SecondCountableTopology H] [T2Space H]

/-- Affine factor map between two graph extensions. -/
def graphFactor (f : X → Y) (χ : K →+ H) (c : H) (p : X × K) : Y × H :=
  (f p.1, χ p.2 + c)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace K] [BorelSpace K] [IsTopologicalAddGroup K]
  [SecondCountableTopology K] [T2Space K] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [T2Space H] in
theorem continuous_graphFactor (f : X → Y) (hf : Continuous f) (χ : K →+ H)
    (hχ : Continuous χ) (c : H) : Continuous (graphFactor f χ c) :=
  (hf.comp continuous_fst).prodMk ((hχ.comp continuous_snd).add continuous_const)

omit [SecondCountableTopology X] [SecondCountableTopology Y]
  [IsTopologicalAddGroup K] [T2Space K] [T2Space H] in
/-- Li–Su (6) transfers a graph measure by an affine factor; no change of times. -/
theorem graphFactor_map (μ : Measure X) (ν : Measure Y) (f : X → Y) (hf : Continuous f)
    (κ : X → K) (hκ : Measurable κ) (ι : Y → H) (hι : Measurable ι)
    (χ : K →+ H) (hχ : Continuous χ) (c : H)
    (hν : μ.map f = ν) (hfactor : ∀ᵐ x ∂μ, ι (f x) = χ (κ x) + c) :
    (phaseGraph μ κ).map (graphFactor f χ c) = phaseGraph ν ι := by
  have hgraph : Measurable (fun x : X => (x, κ x)) := measurable_id.prodMk hκ
  have hgraph' : Measurable (fun y : Y => (y, ι y)) := measurable_id.prodMk hι
  rw [phaseGraph, Measure.map_map (continuous_graphFactor f hf χ hχ c).measurable hgraph,
    phaseGraph, ← hν, Measure.map_map hgraph' hf.measurable]
  apply Measure.map_congr
  filter_upwards [hfactor] with x hx
  simp [graphFactor,hx]

omit [SecondCountableTopology X] [SecondCountableTopology Y]
  [IsTopologicalAddGroup K] [T2Space K] [T2Space H] in
/-- The factor-marginal point is generic on the same rich rebased times. -/
theorem graphFactor_generic (T : ℤ → X → X) (S : ℤ → Y → Y)
    (α : ℤ → K) (β : ℤ → H) (μ : Measure X) (ν : Measure Y)
    (f : X → Y) (hf : Continuous f) (κ : X → K) (hκ : Measurable κ)
    (ι : Y → H) (hι : Measurable ι) (χ : K →+ H) (hχ : Continuous χ) (c : H)
    (hν : μ.map f = ν) (hfactor : ∀ᵐ x ∂μ, ι (f x) = χ (κ x) + c)
    (hfT : ∀ t x, f (T t x) = S t (f x)) (hrot : ∀ t, χ (α t) = β t)
    (w : X) (d : K) (G : ℕ → Finset ℤ)
    (hg : Generic (phaseAction T α) (w,d) G (phaseGraph μ κ)) :
    Generic (phaseAction S β) (f w,χ d + c) G (phaseGraph ν ι) := by
  have heq : ∀ t p, graphFactor f χ c (phaseAction T α t p) =
      phaseAction S β t (graphFactor f χ c p) := by
    intro t p
    simp only [graphFactor,phaseAction,hfT,map_add,hrot]
    congr 1
    abel
  have he := generic_map hg (graphFactor f χ c) (continuous_graphFactor f hf χ hχ c) heq
  rw [graphFactor_map μ ν f hf κ hκ ι hι χ hχ c hν hfactor] at he
  exact he

omit [SecondCountableTopology X] [SecondCountableTopology Y]
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [IsTopologicalAddGroup K]
  [SecondCountableTopology K] [T2Space K] [TopologicalSpace H] [BorelSpace H]
  [IsTopologicalAddGroup H] [SecondCountableTopology H] [T2Space H] in
/-- Step 4 support transport: the conull assertion of Li–Su Lemma 2.19 on the
face graph is pulled back along its graph factor using (6) and (7). -/
theorem face_joint_support (μ : Measure X) (ν : Measure Y) (f : X → Y) (hf : Continuous f)
    (κ : X → K) (ι : Y → H) (hι : Measurable ι) (χ : K →+ H) (c : H)
    (hν : μ.map f = ν) (hfactor : ∀ᵐ x ∂μ, ι (f x) = χ (κ x) + c)
    (w : X) (d : K) (J : K → Measure (X × X)) (Jface : H → Measure (Y × Y))
    (hJmap : ∀ s, (J s).map (facePairMap f) = Jface (χ s))
    (h219 : ∀ᵐ q ∂phaseGraph ν ι, (f w,q.1) ∈ (Jface (q.2 - (χ d + c))).support) :
    ∀ᵐ x ∂μ, (f w,f x) ∈ ((J (κ x - d)).map (facePairMap f)).support := by
  have h1 := ae_of_ae_map (measurable_id.prodMk hι).aemeasurable h219
  have h2 := ae_of_ae_map hf.measurable.aemeasurable (hν.symm ▸ h1)
  filter_upwards [h2,hfactor] with x hx hx'
  change (f w,f x) ∈ (Jface (ι (f x) - (χ d + c))).support at hx
  rw [hx', show χ (κ x) + c - (χ d + c) = χ (κ x - d) by rw [map_sub]; abel] at hx
  rw [hJmap]
  exact hx

end MoreiraVersteegenGrowth
