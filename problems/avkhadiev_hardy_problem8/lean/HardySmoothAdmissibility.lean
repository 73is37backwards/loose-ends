module
public import problems.avkhadiev_hardy_problem8.lean.HardyMollifier
public import problems.avkhadiev_hardy_problem8.lean.HardyMollifierDCT
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped NNReal ContDiff Topology
namespace HardySmoothAdmissibility
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [HasContDiffBump E]
  (μ : Measure E) [IsAddHaarMeasure μ]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [HasContDiffBump E] [IsAddHaarMeasure μ] in
/-- A common compact support controls the weight without global boundedness. -/
theorem weighted_limit_on_compact {Y : Type*} [NormedAddCommGroup Y]
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (K : Set E) (hK : IsCompact K) (W : E → ℝ) (F : ℕ → E → Y) (f : E → Y)
    (p B : ℝ) (hp : 0 < p) (hB : 0 ≤ B)
    (hW : ContinuousOn W K) (hW0 : ∀ x ∈ K, 0 ≤ W x)
    (hF : ∀ i, AEStronglyMeasurable (F i) (ν.restrict K))
    (hFbound : ∀ i, ∀ᵐ x ∂ν.restrict K, ‖F i x‖ ≤ B)
    (hconv : ∀ᵐ x ∂ν.restrict K, Tendsto (fun i => F i x) atTop (𝓝 (f x)))
    (hFzero : ∀ i, ∀ᵐ x ∂ν, x ∉ K → F i x = 0)
    (hfzero : ∀ᵐ x ∂ν, x ∉ K → f x = 0) :
    Tendsto (fun i => ∫ x, W x * ‖F i x‖^p ∂ν) atTop
      (𝓝 (∫ x, W x * ‖f x‖^p ∂ν)) := by
  let : IsFiniteMeasure (ν.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hK.bddAbove_image hW
  have hwbound : ∀ᵐ x ∂ν.restrict K, 0 ≤ W x ∧ W x ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact ⟨hW0 x hx, hC (mem_image_of_mem W hx)⟩
  exact HardyMollifierDCT.weighted_rpow_DCT_support K W F f p B C hp hB
    (hW.aestronglyMeasurable hK.measurableSet) hF hwbound hFbound hconv hFzero hfzero

/-- Mass and energy use arbitrary continuous nonnegative weights on the open
set only; no global bounds or assumptions about its boundary are made. -/
def mass (Ω : Set E) (W : E → ℝ) (p : ℝ) (f : E → ℝ) : ℝ :=
  ∫ x in Ω, W x * ‖f x‖ ^ p ∂μ

def energy (Ω : Set E) (W : E → ℝ) (p : ℝ) (f : E → ℝ) : ℝ :=
  ∫ x in Ω, W x * ‖fderiv ℝ f x‖ ^ p ∂μ

/-- Exact smooth-test bridge via common compactly supported mollifiers, including
actual gradient and function integrals. The only assumed inequality is the
one for smooth compactly supported tests. -/
theorem smooth_inequality_extends_lipschitz
    (Ω : Set E) (ho : IsOpen Ω) (Wm Wg : E → ℝ) (p c : ℝ)
    (hp : 0 < p)
    (hWm : ContinuousOn Wm Ω) (hWg : ContinuousOn Wg Ω)
    (hWm0 : ∀ x ∈ Ω, 0 ≤ Wm x) (hWg0 : ∀ x ∈ Ω, 0 ≤ Wg x)
    (hSmooth : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ω →
      c * mass μ Ω Wm p g ≤ energy μ Ω Wg p g)
    (f : E → ℝ) (C : ℝ≥0) (hf : LipschitzWith C f)
    (hcomp : HasCompactSupport f) (hs : tsupport f ⊆ Ω) :
    c * mass μ Ω Wm p f ≤ energy μ Ω Wg p f := by
  obtain ⟨K,hK,hKO,hfK,g,hg,hconv,hgrad,hgradbound,B,hBf,hBg⟩ :=
    HardyMollifier.mollified_approximants_in_open μ Ω ho f C hf hcomp hs
  let ν := μ.restrict Ω
  have hB : 0 ≤ B := (norm_nonneg (f 0)).trans (hBf 0)
  have hKzero : ∀ (u : E → ℝ), tsupport u ⊆ K → ∀ x ∉ K, u x = 0 := by
    intro u hu x hx
    by_contra! hne
    exact hx (hu (subset_closure hne))
  have hKgradzero : ∀ (u : E → ℝ), tsupport u ⊆ K → ∀ x ∉ K, fderiv ℝ u x = 0 := by
    intro u hu x hx
    exact fderiv_of_notMem_tsupport ℝ (fun h => hx (hu h))
  have hm : Tendsto (fun i => mass μ Ω Wm p (g i)) atTop (𝓝 (mass μ Ω Wm p f)) := by
    exact weighted_limit_on_compact ν K hK Wm g f p B hp hB (hWm.mono hKO)
      (fun x hx => hWm0 x (hKO hx))
      (fun i => (hg i).1.continuous.aestronglyMeasurable)
      (fun i => ae_of_all _ (hBg i)) (ae_of_all _ hconv)
      (fun i => ae_of_all _ (hKzero _ (hg i).2)) (ae_of_all _ (hKzero _ hfK))
  have he : Tendsto (fun i => energy μ Ω Wg p (g i)) atTop (𝓝 (energy μ Ω Wg p f)) := by
    exact weighted_limit_on_compact ν K hK Wg (fun i => fderiv ℝ (g i)) (fderiv ℝ f) p (C:ℝ)
      hp C.coe_nonneg (hWg.mono hKO) (fun x hx => hWg0 x (hKO hx))
      (fun i => (measurable_fderiv ℝ (g i)).aestronglyMeasurable)
      (fun i => ae_of_all _ (hgradbound i)) (ae_restrict_of_ae (ae_restrict_of_ae hgrad))
      (fun i => ae_of_all _ (hKgradzero _ (hg i).2)) (ae_of_all _ (hKgradzero _ hfK))
  apply HardyMollifierDCT.hardy_inequality_of_integral_limits c _ _ _ _ hm he
  filter_upwards with i
  have hcompg : HasCompactSupport (g i) := hK.of_isClosed_subset (isClosed_tsupport _) (hg i).2
  exact hSmooth (g i) (hg i).1 hcompg ((hg i).2.trans hKO)

/-- The actual weighted Hardy mass and energy, using d=dist(x,F) on Ω=Fᶜ. -/
def hardyMass (F : Set E) (p : ℝ) (f : E → ℝ) : ℝ :=
  mass μ Fᶜ (fun x => Metric.infDist x F ^ (-2 : ℝ)) p f

def hardyEnergy (F : Set E) (p : ℝ) (f : E → ℝ) : ℝ :=
  energy μ Fᶜ (fun x => Metric.infDist x F ^ (p-2)) p f

/-- The Hardy inequality on the complement of an arbitrary nonempty closed
set, extended from smooth admissible tests to globally Lipschitz compact tests
whose topological support lies inside that complement. -/
theorem hardy_smooth_extends_lipschitz
    (F : Set E) (hF : IsClosed F) (hne : F.Nonempty) (p c : ℝ) (hp : 0 < p)
    (hSmooth : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Fᶜ →
      c * hardyMass μ F p g ≤ hardyEnergy μ F p g)
    (f : E → ℝ) (C : ℝ≥0) (hf : LipschitzWith C f)
    (hcomp : HasCompactSupport f) (hs : tsupport f ⊆ Fᶜ) :
    c * hardyMass μ F p f ≤ hardyEnergy μ F p f := by
  have hcontinuous (a : ℝ) : ContinuousOn (fun x : E => Metric.infDist x F ^ a) Fᶜ := by
    exact (Metric.continuous_infDist_pt F).continuousOn.rpow_const (fun x hx =>
      Or.inl ((hF.notMem_iff_infDist_pos hne).mp hx).ne')
  exact smooth_inequality_extends_lipschitz μ Fᶜ hF.isOpen_compl _ _ p c hp
    (hcontinuous _) (hcontinuous _)
    (fun x _ => Real.rpow_nonneg Metric.infDist_nonneg _) (fun x _ => Real.rpow_nonneg Metric.infDist_nonneg _)
    hSmooth f C hf hcomp hs

#print axioms weighted_limit_on_compact
#print axioms smooth_inequality_extends_lipschitz
#print axioms hardy_smooth_extends_lipschitz
end
end HardySmoothAdmissibility

end AvkhadievHardyProblem8
