module
public import problems.avkhadiev_hardy_problem8.lean.HardyEffectivePathDataSupport
public import problems.avkhadiev_hardy_problem8.lean.HardySmoothingNorm
public import problems.avkhadiev_hardy_problem8.lean.HardySourceCrosswalk
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open Set MeasureTheory Filter Function Metric
open scoped ENNReal NNReal ContDiff Topology
namespace HardyEffectiveSourceWeights
noncomputable section
open Classical
abbrev E3 := EuclideanSpace ℝ (Fin 3)
open HardySmoothingNorm HardyGlobalPathNorm

def weight (F : Set E3) (x : E3) : ℝ := (infDist x F)^(-2:ℝ)
def kernel (F : Set E3) (u : E3 → ℝ) (x : E3) : ℝ :=
  HardyMovingAverage.kernel (fun z => infDist z F) u x
def power (F : Set E3) (u : E3 → ℝ) (p : ℝ) (x : E3) : ℝ := (kernel F u x)^p

theorem weight_nonneg (F : Set E3) (x : E3) : 0 ≤ weight F x :=
  Real.rpow_nonneg infDist_nonneg _

theorem kernel_nonneg (F : Set E3) (u : E3 → ℝ) (x : E3) : 0 ≤ kernel F u x :=
  mul_nonneg infDist_nonneg (norm_nonneg _)

theorem power_nonneg (F : Set E3) (u : E3 → ℝ) (p : ℝ) (x : E3) : 0 ≤ power F u p x :=
  Real.rpow_nonneg (kernel_nonneg F u x) _

theorem weight_measurable (F : Set E3) : Measurable (fun x => ENNReal.ofReal (weight F x)) :=
  ENNReal.measurable_ofReal.comp ((continuous_infDist_pt F).measurable.pow_const _)

theorem kernel_measurable (F : Set E3) (u : E3 → ℝ) (hu : ContDiff ℝ 1 u) :
    Measurable (kernel F u) :=
  (continuous_infDist_pt F).measurable.mul (hu.continuous_fderiv (by simp)).norm.measurable

theorem power_measurable (F : Set E3) (u : E3 → ℝ) (hu : ContDiff ℝ 1 u) (p : ℝ) :
    Measurable (power F u p) := (kernel_measurable F u hu).pow_const _

/-- The actual weighted measure restricted to any measurable subset
of the open complement agrees with density on ordinary volume there. -/
theorem weighted_restrict (F B : Set E3) (hB : MeasurableSet B) (hsub : B ⊆ Fᶜ) :
    (weightedMeasure F).restrict B = (volume.restrict B).withDensity (fun x => ENNReal.ofReal (weight F x)) := by
  unfold weightedMeasure
  rw [restrict_withDensity hB, Measure.restrict_restrict_of_subset hsub]
  rfl

theorem weighted_integrability_iff (F B : Set E3) (hB : MeasurableSet B) (hsub : B ⊆ Fᶜ)
    (f : E3 → ℝ) :
    IntegrableOn f B (weightedMeasure F) ↔ IntegrableOn (fun x => weight F x*f x) B volume := by
  unfold IntegrableOn
  rw [weighted_restrict F B hB hsub, integrable_withDensity_iff_integrable_smul' (weight_measurable F) (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (weight_nonneg F _), smul_eq_mul]

theorem weighted_setIntegral (F B : Set E3) (hB : MeasurableSet B) (hsub : B ⊆ Fᶜ)
    (f : E3 → ℝ) :
    (∫ x in B, f x ∂weightedMeasure F) = ∫ x in B, weight F x*f x := by
  rw [weighted_restrict F B hB hsub,
      integral_withDensity_eq_integral_toReal_smul (weight_measurable F) (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (weight_nonneg F _), smul_eq_mul]

theorem weighted_compl_restrict (F : Set E3) (hF : IsClosed F) :
    (weightedMeasure F).restrict Fᶜ = weightedMeasure F :=
  weighted_restrict F Fᶜ hF.isOpen_compl.measurableSet (Subset.rfl)

/-- The physical weighted moving-path integrand is exactly the source energy
density on Ω. -/
theorem physical_energy_eq (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty) (u : E3 → ℝ)
    (p : ℝ) (x : E3) (hx : x ∈ Fᶜ) :
    weight F x*power F u p x = (infDist x F)^(p-2)*‖fderiv ℝ u x‖^p := by
  have hd : 0 < infDist x F := (hF.notMem_iff_infDist_pos hne).mp hx
  unfold weight power kernel HardyMovingAverage.kernel
  rw [Real.mul_rpow hd.le (norm_nonneg _), ← mul_assoc, ← Real.rpow_add hd]
  congr 2
  ring

theorem weighted_energy_integrable (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (u : E3 → ℝ) (hu : ContDiff ℝ 1 u) (hcomp : HasCompactSupport u) (hs : tsupport u ⊆ Fᶜ)
    (p : ℝ) (hp : 0 < p) :
    Integrable (power F u p) (weightedMeasure F) := by
  have hi := HardySourceCrosswalk.hardyEnergy_integrable F hF hne p hp u hu hcomp hs
  have hi' : IntegrableOn (fun x => weight F x*power F u p x) Fᶜ volume :=
    hi.integrableOn.congr_fun (fun x hx => (physical_energy_eq F hF hne u p x hx).symm) hF.isOpen_compl.measurableSet
  have h := (weighted_integrability_iff F Fᶜ hF.isOpen_compl.measurableSet Subset.rfl _).2 hi'
  unfold IntegrableOn at h
  rwa [weighted_compl_restrict F hF] at h

theorem weighted_energy_setIntegral (F B : Set E3)
    (hB : MeasurableSet B) (hsub : B ⊆ Fᶜ) (u : E3 → ℝ) (p : ℝ) :
    (∫ x in B, power F u p x ∂weightedMeasure F) =
      ∫ x in B, (infDist x F)^(-2:ℝ)*(HardyMovingAverage.kernel (fun z => infDist z F) u x)^p :=
  weighted_setIntegral F B hB hsub _

theorem physical_path_energy_integrable (F B : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (hB : MeasurableSet B) (hsub : B ⊆ Fᶜ) (u : E3 → ℝ) (hu : ContDiff ℝ 1 u)
    (hcomp : HasCompactSupport u) (hs : tsupport u ⊆ Fᶜ) (p : ℝ) (hp : 0 < p) :
    IntegrableOn (fun x => (infDist x F)^(-2:ℝ)*(HardyMovingAverage.kernel (fun z => infDist z F) u x)^p) B volume :=
  (weighted_integrability_iff F B hB hsub _).1 (weighted_energy_integrable F hF hne u hu hcomp hs p hp).integrableOn

theorem lintegral_energy_eq (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (u : E3 → ℝ) (hu : ContDiff ℝ 1 u) (hcomp : HasCompactSupport u) (hs : tsupport u ⊆ Fᶜ)
    (p : ℝ) (hp : 0 < p) :
    (∫⁻ x, ENNReal.ofReal (power F u p x) ∂weightedMeasure F) =
      ENNReal.ofReal (HardySmoothAdmissibility.hardyEnergy volume F p u) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (weighted_energy_integrable F hF hne u hu hcomp hs p hp)
      (ae_of_all _ (power_nonneg F u p))]
  congr 1
  rw [← weighted_compl_restrict F hF, weighted_setIntegral F Fᶜ hF.isOpen_compl.measurableSet Subset.rfl]
  unfold HardySmoothAdmissibility.hardyEnergy HardySmoothAdmissibility.energy
  exact setIntegral_congr_fun hF.isOpen_compl.measurableSet (fun x hx => physical_energy_eq F hF hne u p x hx)

theorem lintegral_mass_eq (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (u : E3 → ℝ) (hu : ContDiff ℝ 1 u) (hcomp : HasCompactSupport u) (hs : tsupport u ⊆ Fᶜ)
    (p : ℝ) (hp : 0 < p) :
    (∫⁻ x, ENNReal.ofReal |u x| ^ p ∂weightedMeasure F) =
      ENNReal.ofReal (HardySmoothAdmissibility.hardyMass volume F p u) := by
  simp_rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have hi := HardyQuotient.hardyMass_integrable volume F hF hne p hp u hu.continuous hcomp hs
  have hi' : IntegrableOn (fun x => weight F x*|u x|^p) Fᶜ volume := by simpa [weight,Real.norm_eq_abs] using hi.integrableOn
  have hint := (weighted_integrability_iff F Fᶜ hF.isOpen_compl.measurableSet Subset.rfl _).2 hi'
  unfold IntegrableOn at hint
  rw [weighted_compl_restrict F hF] at hint
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun x => Real.rpow_nonneg (abs_nonneg _) _))]
  congr 1
  rw [← weighted_compl_restrict F hF, weighted_setIntegral F Fᶜ hF.isOpen_compl.measurableSet Subset.rfl]
  unfold HardySmoothAdmissibility.hardyMass HardySmoothAdmissibility.mass
  simp [weight,Real.norm_eq_abs]

theorem source_mass_norm (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (u : E3 → ℝ) (hu : ContDiff ℝ 1 u) (hcomp : HasCompactSupport u) (hs : tsupport u ⊆ Fᶜ)
    (p : ℝ) (hp : 0 < p) :
    eLpNorm u (ENNReal.ofReal p) (weightedMeasure F) =
      (ENNReal.ofReal (HardySmoothAdmissibility.hardyMass volume F p u))^(1/p) := by
  rw [eLpNorm_real_eq u hu.continuous.measurable p hp, lintegral_mass_eq F hF hne u hu hcomp hs p hp]

theorem source_energy_norm (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (u : E3 → ℝ) (hu : ContDiff ℝ 1 u) (hcomp : HasCompactSupport u) (hs : tsupport u ⊆ Fᶜ)
    (p : ℝ) (hp : 0 < p) :
    eLpNorm (kernel F u) (ENNReal.ofReal p) (weightedMeasure F) =
      (ENNReal.ofReal (HardySmoothAdmissibility.hardyEnergy volume F p u))^(1/p) := by
  rw [eLpNorm_real_eq _ (kernel_measurable F u hu) p hp]
  simp_rw [abs_of_nonneg (kernel_nonneg F u _), ENNReal.ofReal_rpow_of_nonneg (kernel_nonneg F u _) hp.le]
  exact congrArg (fun z : ℝ≥0∞ => z^(1/p)) (lintegral_energy_eq F hF hne u hu hcomp hs p hp)

#print axioms weighted_restrict
#print axioms weighted_integrability_iff
#print axioms weighted_setIntegral
#print axioms physical_energy_eq
#print axioms weighted_energy_integrable
#print axioms physical_path_energy_integrable
#print axioms lintegral_energy_eq
#print axioms lintegral_mass_eq
#print axioms source_mass_norm
#print axioms source_energy_norm
end
end HardyEffectiveSourceWeights

end AvkhadievHardyProblem8
