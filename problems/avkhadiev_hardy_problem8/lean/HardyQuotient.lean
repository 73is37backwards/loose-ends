module
public import problems.avkhadiev_hardy_problem8.lean.HardySmoothAdmissibility
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped NNReal ContDiff Topology ENNReal
namespace HardyQuotient
open HardySmoothAdmissibility
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The nonnegative mass integrand is supported within the compact support of f,
where the distance weight is continuous. -/
theorem hardyMass_integrable
    (F : Set E) (hF : IsClosed F) (hne : F.Nonempty) (p : ℝ) (hp : 0 < p)
    (f : E → ℝ) (hf : Continuous f) (hcomp : HasCompactSupport f)
    (hs : tsupport f ⊆ Fᶜ) :
    Integrable (fun x => Metric.infDist x F ^ (-2 : ℝ) * ‖f x‖ ^ p) μ := by
  let w : E → ℝ := fun x => Metric.infDist x F ^ (-2 : ℝ) * ‖f x‖ ^ p
  have hwc : ContinuousOn (fun x : E => Metric.infDist x F ^ (-2 : ℝ)) (tsupport f) :=
    (Metric.continuous_infDist_pt F).continuousOn.rpow_const (fun x hx =>
      Or.inl ((hF.notMem_iff_infDist_pos hne).mp (hs hx)).ne')
  have hfc : ContinuousOn (fun x : E => ‖f x‖ ^ p) (tsupport f) :=
    hf.norm.continuousOn.rpow_const (fun _ _ => Or.inr hp.le)
  have hw : ContinuousOn w (tsupport f) := hwc.mul hfc
  have hsupport : Function.support w ⊆ tsupport f := by
    intro x hx
    apply subset_closure
    by_contra hzero
    have hz : f x = 0 := by simpa only [Function.mem_support, not_not] using hzero
    have hwzero : w x = 0 := by
      change Metric.infDist x F ^ (-2 : ℝ) * ‖f x‖ ^ p = 0
      rw [hz,norm_zero,Real.zero_rpow hp.ne',mul_zero]
    exact hx hwzero
  exact (integrableOn_iff_integrable_of_support_subset hsupport).mp
    (ContinuousOn.integrableOn_compact hcomp hw)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A nonzero continuous admissible function has strictly positive Hardy mass. -/
theorem hardyMass_pos
    (F : Set E) (hF : IsClosed F) (hne : F.Nonempty) (p : ℝ) (hp : 0 < p)
    (f : E → ℝ) (hf : Continuous f) (hcomp : HasCompactSupport f)
    (hs : tsupport f ⊆ Fᶜ) (hfne : f ≠ 0) :
    0 < hardyMass μ F p f := by
  let w : E → ℝ := fun x => Metric.infDist x F ^ (-2 : ℝ) * ‖f x‖ ^ p
  have hwi : IntegrableOn w Fᶜ μ := (hardyMass_integrable μ F hF hne p hp f hf hcomp hs).integrableOn
  have hw0 : 0 ≤ᵐ[μ.restrict Fᶜ] w := ae_of_all _ (fun x =>
    mul_nonneg (Real.rpow_nonneg Metric.infDist_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hsn : (Function.support f).Nonempty := by
    by_contra h
    apply hfne
    funext x
    by_contra! hx
    exact h ⟨x,hx⟩
  have hsub : Function.support f ⊆ Function.support w ∩ Fᶜ := by
    intro x hx
    have hxF := hs (subset_closure hx)
    have hd : 0 < Metric.infDist x F := (hF.notMem_iff_infDist_pos hne).mp hxF
    have hwpos : 0 < w x := mul_pos (Real.rpow_pos_of_pos hd _) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _)
    exact ⟨ne_of_gt hwpos,hxF⟩
  have hmeasure : 0 < μ (Function.support w ∩ Fᶜ) :=
    (hf.isOpen_support.measure_pos μ hsn).trans_le (measure_mono hsub)
  exact (setIntegral_pos_iff_support_of_nonneg_ae hw0 hwi).mpr hmeasure

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [IsAddHaarMeasure μ] in
theorem hardyMass_zero (F : Set E) (p : ℝ) (hp : 0 < p) :
    hardyMass μ F p (0 : E → ℝ) = 0 := by
  simp [hardyMass, mass,Real.zero_rpow hp.ne']

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [IsAddHaarMeasure μ] in
theorem hardyMass_nonneg (F : Set E) (p : ℝ) (f : E → ℝ) :
    0 ≤ hardyMass μ F p f := by
  apply integral_nonneg
  intro x
  exact mul_nonneg (Real.rpow_nonneg Metric.infDist_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsAddHaarMeasure μ] in
theorem hardyEnergy_nonneg (F : Set E) (p : ℝ) (f : E → ℝ) :
    0 ≤ hardyEnergy μ F p f := by
  apply integral_nonneg
  intro x
  exact mul_nonneg (Real.rpow_nonneg Metric.infDist_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- The original quotient uses nonzero C^1 tests. Allowing k=∞ also gives
exactly the smooth-test quotient as a separate specialization. -/
def Admissible (k : ℕ∞) (F : Set E) (f : E → ℝ) : Prop :=
  ContDiff ℝ k f ∧ HasCompactSupport f ∧ tsupport f ⊆ Fᶜ ∧ f ≠ 0

def quotients (k : ℕ∞) (F : Set E) (p : ℝ) : Set ℝ :=
  {q | ∃ f : E → ℝ, Admissible k F f ∧ q = hardyEnergy μ F p f / hardyMass μ F p f}

def hardyConstant (k : ℕ∞) (F : Set E) (p : ℝ) : ℝ := sInf (quotients μ k F p)

omit [MeasurableSpace E] [BorelSpace E] in
/-- If the open complement is nonempty, it has an actual nonzero admissible bump test. -/
theorem exists_admissible (k : ℕ∞) (F : Set E) (hF : IsClosed F) (hproper : (Fᶜ).Nonempty) :
    ∃ f : E → ℝ, Admissible k F f := by
  obtain ⟨x,hx⟩ := hproper
  obtain ⟨f,hs,hcomp,hf,_,hfx⟩ := exists_contDiff_tsupport_subset (n := k)
    (hF.isOpen_compl.mem_nhds hx)
  have hfne : f ≠ 0 := by
    intro h
    rw [h] at hfx
    norm_num at hfx
  exact ⟨f,hf,hcomp,hs,hfne⟩

omit [BorelSpace E] [IsAddHaarMeasure μ] in
theorem quotients_nonempty (k : ℕ∞) (F : Set E) (hF : IsClosed F) (hproper : (Fᶜ).Nonempty)
    (p : ℝ) : (quotients μ k F p).Nonempty := by
  obtain ⟨f,hf⟩ := exists_admissible k F hF hproper
  exact ⟨_,f,hf,rfl⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsAddHaarMeasure μ] in
theorem quotients_bddBelow (k : ℕ∞) (F : Set E) (p : ℝ) :
    BddBelow (quotients μ k F p) := by
  refine ⟨0, ?_⟩
  rintro q ⟨f,hf,rfl⟩
  exact div_nonneg (hardyEnergy_nonneg μ F p f) (hardyMass_nonneg μ F p f)

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsAddHaarMeasure μ] in
/-- The exact infimum is a lower bound for each nonzero admissible test. -/
theorem hardyConstant_le_quotient (k : ℕ∞) (F : Set E) (p : ℝ) (f : E → ℝ)
    (hf : Admissible k F f) :
    hardyConstant μ k F p ≤ hardyEnergy μ F p f / hardyMass μ F p f :=
  csInf_le (quotients_bddBelow μ k F p) ⟨f,hf,rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Removing the quotient denominator gives the universal inequality on all
C^k compactly supported tests, including the zero test. -/
theorem hardyConstant_test_lower (k : ℕ∞) (F : Set E) (hF : IsClosed F)
    (hne : F.Nonempty) (p : ℝ) (hp : 0 < p) (f : E → ℝ)
    (hf : ContDiff ℝ k f) (hcomp : HasCompactSupport f) (hs : tsupport f ⊆ Fᶜ) :
    hardyConstant μ k F p * hardyMass μ F p f ≤ hardyEnergy μ F p f := by
  by_cases hfne : f = 0
  · rw [hfne, hardyMass_zero μ F p hp, mul_zero]
    exact hardyEnergy_nonneg μ F p 0
  · have hm := hardyMass_pos μ F hF hne p hp f hf.continuous hcomp hs hfne
    exact (le_div_iff₀ hm).mp (hardyConstant_le_quotient μ k F p f ⟨hf,hcomp,hs,hfne⟩)

omit [FiniteDimensional ℝ E] in
/-- In particular, the original C^1 quotient infimum gives the inequality on
all C-infinity tests used by the mollification bridge. -/
theorem hardyConstant_c1_smooth_lower (F : Set E) (hF : IsClosed F) (hne : F.Nonempty)
    (p : ℝ) (hp : 0 < p) (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport f) (hs : tsupport f ⊆ Fᶜ) :
    hardyConstant μ 1 F p * hardyMass μ F p f ≤ hardyEnergy μ F p f :=
  hardyConstant_test_lower μ 1 F hF hne p hp f (hf.of_le (by simp)) hcomp hs

/-- Converse: every real number imposing the universal test inequality is
below the quotient infimum (when the class is nonempty). -/
theorem le_hardyConstant_of_test_lower (k : ℕ∞) (F : Set E)
    (hF : IsClosed F) (hne : F.Nonempty) (hproper : (Fᶜ).Nonempty)
    (p : ℝ) (hp : 0 < p) (c : ℝ)
    (hlower : ∀ f : E → ℝ, ContDiff ℝ k f → HasCompactSupport f → tsupport f ⊆ Fᶜ →
        c * hardyMass μ F p f ≤ hardyEnergy μ F p f) : c ≤ hardyConstant μ k F p := by
  apply le_csInf (quotients_nonempty μ k F hF hproper p)
  rintro q ⟨f,⟨hf,hcomp,hs,hfne⟩,rfl⟩
  have hm := hardyMass_pos μ F hF hne p hp f hf.continuous hcomp hs hfne
  exact (le_div_iff₀ hm).mpr (hlower f hf hcomp hs)

end
end HardyQuotient

#print axioms HardyQuotient.hardyMass_integrable
#print axioms HardyQuotient.hardyMass_pos
#print axioms HardyQuotient.hardyMass_zero
#print axioms HardyQuotient.hardyEnergy_nonneg
#print axioms HardyQuotient.exists_admissible
#print axioms HardyQuotient.hardyConstant_test_lower
#print axioms HardyQuotient.hardyConstant_c1_smooth_lower
#print axioms HardyQuotient.le_hardyConstant_of_test_lower

end AvkhadievHardyProblem8
