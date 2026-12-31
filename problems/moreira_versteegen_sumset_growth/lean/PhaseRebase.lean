module
public import problems.moreira_versteegen_sumset_growth.lean.PhaseClassical
public import problems.moreira_versteegen_sumset_growth.lean.PhaseProjection
public import problems.moreira_versteegen_sumset_growth.lean.PhaseJoining

@[expose] public section

namespace MoreiraVersteegenGrowth
open Finset Filter Topology TopologicalSpace MeasureTheory
open scoped BigOperators BoundedContinuousFunction ENNReal

variable {X K : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [MetrizableSpace X] [SecondCountableTopology X]
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [AddCommGroup K] [IsTopologicalAddGroup K] [CompactSpace K] [MetrizableSpace K]
  [SecondCountableTopology K] [T2Space K]

/-- Prefix-rich rebasing: all selected time sets remain inside the original prefixes.
This is the growth-sensitive replacement for Li–Su Lemma 2.16. -/
theorem rich_rebase (inputsX : ErgodicInputs X) (inputsGraph : ErgodicInputs (X × K))
    (T : ℤ → X → X) (hT : ∀ t, Continuous (T t))
    (hadd : ∀ a b x, T (a+b) x = T a (T b x)) (hzero : ∀ x, T 0 x = x)
    (α : ℤ →+ K) (μ : ProbabilityMeasure X) (hErg : Ergodic (T 1) (μ : Measure X))
    (κ : X → K) (hκ : Measurable κ)
    (hfactor : ∀ᵐ x ∂(μ : Measure X), κ (T 1 x) = κ x + α 1)
    (w : X) {h : ℕ → ℕ} (hh : ∀ n, 0 < h n) {F : ℕ → Finset ℤ}
    {M : ℕ → ℕ} (hr : RichSequence h F M) (hgen : Generic T w F μ) :
    ∃ (d : K) (σ : ℕ → ℕ) (G : ℕ → Finset ℤ), StrictMono σ ∧
      (∀ n, G n ⊆ F (σ n)) ∧ RichSequence h G (M ∘ σ) ∧
      Generic (phaseAction T α) (w,d) G (phaseGraph μ κ) := by
  classical
  let S := phaseAction T α
  have hS : ∀ t, Continuous (S t) := fun t =>
    ((hT t).comp continuous_fst).prodMk (continuous_snd.add continuous_const)
  have hSa : ∀ a b x, S (a+b) x = S a (S b x) := by
    intro a b x
    change (T (a+b) x.1, x.2 + α (a+b)) = (T a (T b x.1), (x.2+α b)+α a)
    rw [hadd,map_add]
    congr 1
    abel
  have hSz : ∀ x, S 0 x = x := by
    intro x
    simp [S,phaseAction,hzero]
  obtain ⟨ρ,σ,hσ,hρ,hρInv⟩ := rich_generic_limit S (w,0) hS hSa hr
  have hpg : Generic T w (F ∘ σ) ((ρ : Measure (X × K)).map Prod.fst) :=
    generic_map hρ Prod.fst continuous_fst (fun _ _ => rfl)
  have hProj : (ρ : Measure (X × K)).map Prod.fst = (μ : Measure X) := by
    have : IsProbabilityMeasure ((ρ : Measure (X × K)).map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
    exact generic_unique hpg (generic_comp hgen hσ)
  obtain ⟨dec⟩ := inputsGraph.decompose (S 1) ρ hρInv
  obtain ⟨testsX,hdX⟩ := inputsX.dense_tests
  obtain ⟨testsG,hdG⟩ := inputsGraph.dense_tests
  have hBase : ∀ᵐ x ∂(μ : Measure X), ∀ j,
      Tendsto (fun L : ℕ => prefixAverage (block L 0) (fun t => testsX j (T t x)))
        atTop (𝓝 (∫ x, testsX j x ∂μ)) := by
    rw [ae_all_iff]
    intro j
    exact inputsX.birkhoff T hT hadd hzero μ hErg (testsX j)
  let testsP : ℕ → (X × K) →ᵇ ℝ := fun j =>
    (testsX j).compContinuous ⟨Prod.fst, continuous_fst⟩
  have hComp : ∀ᵐ η : ProbabilityMeasure (X × K)
      ∂(dec.distribution : Measure (ProbabilityMeasure (X × K))),
      ∀ᵐ y ∂(η : Measure (X × K)), ∀ j,
        Tendsto (fun L : ℕ => prefixAverage (block L 0)
          (fun t => testsX j (Prod.fst (S t y))))
          atTop (𝓝 (∫ y : X × K, testsX j (Prod.fst y) ∂(η : Measure (X × K)))) := by
    simpa only [testsP, BoundedContinuousFunction.compContinuous_apply,ContinuousMap.coe_mk]
      using dec.ae_birkhoff inputsGraph hS hSa hSz testsP
  have hProjComp := component_projection_fixed hT Prod.fst continuous_fst
    (fun _ _ => rfl) μ ρ hProj (dec.distribution : Measure (ProbabilityMeasure (X × K)))
    testsX hdX dec.barycenter probability_measure_eval_measurable hBase hComp
  obtain ⟨η,hηSupp,hηErg,hηProj⟩ :=
    (dec.ae_support.and (dec.components_ergodic.and hProjComp)).exists
  obtain ⟨τ,G,hτ,hsub,hG,hg⟩ := select_supported_component hS hSa hh
    (hr.comp hσ) ρ η hρ (dec.distribution : Measure (ProbabilityMeasure (X × K)))
    testsG hdG hηSupp (fun U hU => dec.barycenter U hU.measurableSet)
    (fun U hU => probability_measure_eval_measurable U hU.measurableSet)
    (dec.ae_birkhoff inputsGraph hS hSa hSz testsG)
  obtain ⟨c,hc⟩ := ergodic_lift_is_shifted_graph T α κ hκ μ η hηProj hηErg hfactor
  have hg' : Generic (phaseAction T α) (w,0) G (phaseGraph μ (fun x => κ x + c)) := by
    rw [← hc]
    exact hg
  refine ⟨-c,σ ∘ τ,G,hσ.comp hτ,hsub,?_,generic_shifted_graph_rebase T α κ hκ μ w c G hg'⟩
  exact hG

end MoreiraVersteegenGrowth
