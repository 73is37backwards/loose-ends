module
public import problems.moreira_versteegen_sumset_growth.lean.PhaseRebase
public import problems.moreira_versteegen_sumset_growth.lean.RichStepInputs

@[expose] public section

namespace MoreiraVersteegenGrowth
open Finset Filter Topology TopologicalSpace MeasureTheory
open scoped BigOperators BoundedContinuousFunction ENNReal
attribute [local instance] Classical.propDecidable

variable {W Z K : Type*}
  [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W]
  [CompactSpace W] [MetrizableSpace W] [SecondCountableTopology W]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [CompactSpace Z] [MetrizableSpace Z] [SecondCountableTopology Z]
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [AddCommGroup K] [IsTopologicalAddGroup K] [CompactSpace K] [MetrizableSpace K]
  [SecondCountableTopology K] [T2Space K]

omit [CompactSpace W] [MetrizableSpace W] [SecondCountableTopology W]
  [CompactSpace Z] [MetrizableSpace Z] [SecondCountableTopology Z]
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [IsTopologicalAddGroup K]
  [CompactSpace K] [MetrizableSpace K] [SecondCountableTopology K] [T2Space K] in
lemma factor_pullback_equiv {T : ℤ → W → W} {S : ℤ → Z → Z}
    (α : ℤ →+ K) (μ : Measure W) (ν : Measure Z)
    (L : W → Z) (hL : Continuous L) (hLT : ∀ t x, L (T t x) = S t (L x))
    (hLm : μ.map L = ν) (ι : Z → K)
    (hιEquiv : ∀ᵐ x ∂ν, ι (S 1 x) = ι x + α 1) :
    ∀ᵐ x ∂μ, (ι ∘ L) (T 1 x) = (ι ∘ L) x + α 1 := by
  have he : ∀ᵐ x ∂(μ.map L), ι (S 1 x) = ι x + α 1 := by rw [hLm]; exact hιEquiv
  filter_upwards [ae_of_ae_map hL.measurable.aemeasurable he] with x hx
  simpa only [Function.comp_apply,hLT] using hx

omit [CompactSpace W] [MetrizableSpace W] [SecondCountableTopology W]
  [CompactSpace Z] [MetrizableSpace Z] [SecondCountableTopology Z]
  [CompactSpace K] [MetrizableSpace K] in
/-- Two equal face factors have a constant phase difference on the ergodic base. -/
theorem phase_difference_of_equal_factors {T : ℤ → W → W} {S : ℤ → Z → Z}
    (α : ℤ →+ K) (μ : Measure W) (ν : Measure Z) (hErg : Ergodic (T 1) μ)
    (L U : W → Z) (hL : Continuous L) (hU : Continuous U)
    (hLT : ∀ t x, L (T t x) = S t (L x)) (hUT : ∀ t x, U (T t x) = S t (U x))
    (hLm : μ.map L = ν) (hUm : μ.map U = ν)
    (ι : Z → K) (hι : Measurable ι)
    (hιEquiv : ∀ᵐ x ∂ν, ι (S 1 x) = ι x + α 1) :
    ∃ r : K, ∀ᵐ x ∂μ, ι (U x) = ι (L x) + r := by
  exact phase_difference_const T α μ hErg (ι ∘ L) (ι ∘ U)
    (hι.comp hL.measurable) (hι.comp hU.measurable)
    (factor_pullback_equiv α μ ν L hL hLT hLm ι hιEquiv)
    (factor_pullback_equiv α μ ν U hU hUT hUm ι hιEquiv)

omit [CompactSpace Z] in
/-- Quantitative phase-return lemma: the offset is fixed in advance, and open
neighborhood returns occur at positive relative frequency along genuinely rich
prefix times. The only Li–Su input here is their qualitative graph-support
Lemma 2.17. -/
theorem rich_phase_returns_with_offset
    (inputsW : ErgodicInputs W) (inputsGraph : ErgodicInputs (W × K))
    (T : ℤ → W → W) (S : ℤ → Z → Z) (hT : ∀ t, Continuous (T t))
    (hadd : ∀ a b x, T (a+b) x = T a (T b x)) (hzero : ∀ x, T 0 x = x)
    (α : ℤ →+ K) (μ : ProbabilityMeasure W) (ν : ProbabilityMeasure Z)
    (hErg : Ergodic (T 1) (μ : Measure W))
    (L U : W → Z) (hL : Continuous L) (hU : Continuous U)
    (hLT : ∀ t x, L (T t x) = S t (L x)) (hUT : ∀ t x, U (T t x) = S t (U x))
    (hLm : (μ : Measure W).map L = (ν : Measure Z))
    (hUm : (μ : Measure W).map U = (ν : Measure Z))
    (ι : Z → K) (hι : Measurable ι)
    (hιEquiv : ∀ᵐ x ∂(ν : Measure Z), ι (S 1 x) = ι x + α 1)
    (r : K) (hrPhase : ∀ᵐ x ∂(μ : Measure W), ι (U x) = ι (L x) + r)
    (w : W) {h : ℕ → ℕ} (hh : ∀ n, 0 < h n) {F : ℕ → Finset ℤ} {M : ℕ → ℕ}
    (hRich : RichSequence h F M) (hgen : Generic T w F μ)
    (hsupp : U w ∈ (ν : Measure Z).support)
    (h217 : ∀ (G : ℕ → Finset ℤ), OrdinaryFolner G → ∀ p : Z × K,
      Generic (phaseAction S α) p G (phaseGraph ν ι) →
      p.1 ∈ (ν : Measure Z).support → p ∈ (phaseGraph ν ι).support)
    (V : Set Z) (hV : IsOpen V) (hUV : U w ∈ V)
    (O : Set K) (hO : IsOpen O) (h0O : 0 ∈ O) :
    ∃ (G : ℕ → Finset ℤ) (N : ℕ → ℕ) (c : ℝ), 0 < c ∧ RichSequence h G N ∧
      ∀ᶠ n in atTop, c * (G n).card ≤
        ((G n).filter fun t => S t (L w) ∈ V ∧ α t - r ∈ O).card := by
  classical
  let κ := ι ∘ L
  have hκ : Measurable κ := hι.comp hL.measurable
  have hκEquiv := factor_pullback_equiv α μ ν L hL hLT hLm ι hιEquiv
  obtain ⟨d,σ,G,hσ,hsub,hG,hg⟩ := rich_rebase inputsW inputsGraph T hT hadd hzero
    α μ hErg κ hκ hκEquiv w hh hRich hgen
  have hLg : Generic (phaseAction S α) (L w,d) G (phaseGraph ν ι) := by
    have he : ∀ᵐ x ∂(μ : Measure W), ι (L x) = (AddMonoidHom.id K) (κ x) + 0 :=
      Eventually.of_forall fun x => by simp [κ]
    simpa using graphFactor_generic T S α α μ ν L hL κ hκ ι hι (AddMonoidHom.id K)
      continuous_id 0 hLm he hLT (fun _ => rfl) w d G hg
  have hUg : Generic (phaseAction S α) (U w,d+r) G (phaseGraph ν ι) := by
    have he : ∀ᵐ x ∂(μ : Measure W), ι (U x) = (AddMonoidHom.id K) (κ x) + r := by
      simpa [κ] using hrPhase
    simpa using graphFactor_generic T S α α μ ν U hU κ hκ ι hι (AddMonoidHom.id K)
      continuous_id r hUm he hUT (fun _ => rfl) w d G hg
  have hsupport := h217 G hG.ordinary (U w,d+r) hUg hsupp
  let P : Set (Z × K) := V ×ˢ {z | z - (d+r) ∈ O}
  have hP : IsOpen P := hV.prod (hO.preimage (continuous_id.sub continuous_const))
  have hp : (U w,d+r) ∈ P := by simpa [P] using And.intro hUV h0O
  have hρP := (Measure.mem_support_iff_forall (U w,d+r)).mp hsupport P (hP.mem_nhds hp)
  have : IsProbabilityMeasure (phaseGraph ν ι) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMk hι).aemeasurable).2 inferInstance
  obtain ⟨c,hc,hFreq⟩ := generic_open_positive_fraction hLg hG.nonempty hP hρP
  refine ⟨G,M ∘ σ,c,hc,hG,?_⟩
  filter_upwards [hFreq] with n hn
  have hsub : ((G n).filter fun t => phaseAction S α t (L w,d) ∈ P) ⊆
      ((G n).filter fun t => S t (L w) ∈ V ∧ α t - r ∈ O) := by
    intro t ht
    obtain ⟨ht1,ht2⟩ := mem_filter.mp ht
    change S t (L w) ∈ V ∧ d + α t - (d+r) ∈ O at ht2
    rw [show d + α t - (d+r) = α t - r by abel] at ht2
    exact mem_filter.mpr ⟨ht1,ht2⟩
  have hn' : c * (G n).card ≤ (((G n).filter fun t => phaseAction S α t (L w,d) ∈ P).card : ℝ) := by
    convert hn using 1
    apply congrArg (fun s : Finset ℤ => (s.card : ℝ))
    ext t
    simp
  have hcard := (Nat.cast_le.mpr (card_le_card hsub) : (_:ℝ) ≤ _)
  exact hn'.trans hcard

end MoreiraVersteegenGrowth
