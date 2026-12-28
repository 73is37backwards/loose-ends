module
public import problems.avkhadiev_hardy_problem8.lean.HardyMain
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory Set Metric
open scoped ContDiff Gradient
namespace HardySourceCrosswalk
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The actual weighted C¹ energy is finite, not a totalized nonintegrable integral. -/
theorem hardyEnergy_integrable {n : ℕ} (F : Set (E n)) (hF : IsClosed F)
    (hne : F.Nonempty) (p : ℝ) (hp : 0 < p) (f : E n → ℝ)
    (hf : ContDiff ℝ 1 f) (hcomp : HasCompactSupport f) (hs : tsupport f ⊆ Fᶜ) :
    Integrable (fun x => Metric.infDist x F ^ (p-2) * ‖fderiv ℝ f x‖ ^ p) := by
  let w : E n → ℝ := fun x => Metric.infDist x F ^ (p-2) * ‖fderiv ℝ f x‖ ^ p
  have hwc : ContinuousOn (fun x : E n => Metric.infDist x F ^ (p-2)) (tsupport f) :=
    (Metric.continuous_infDist_pt F).continuousOn.rpow_const (fun x hx =>
      Or.inl ((hF.notMem_iff_infDist_pos hne).mp (hs hx)).ne')
  have hfc : ContinuousOn (fun x : E n => ‖fderiv ℝ f x‖ ^ p) (tsupport f) :=
    (hf.continuous_fderiv (by simp)).norm.continuousOn.rpow_const (fun _ _ => Or.inr hp.le)
  have hsupport : Function.support w ⊆ tsupport f := by
    intro x hx
    by_contra hnot
    have hz : fderiv ℝ f x = 0 := fderiv_of_notMem_tsupport ℝ hnot
    have hwzero : w x = 0 := by
      change Metric.infDist x F ^ (p-2) * ‖fderiv ℝ f x‖ ^ p = 0
      rw [hz,norm_zero,Real.zero_rpow hp.ne',mul_zero]
    exact hx hwzero
  exact (integrableOn_iff_integrable_of_support_subset hsupport).mp
    (ContinuousOn.integrableOn_compact hcomp (hwc.mul hfc))

/-- For an interior point of any proper open Euclidean domain, the distance
used by Lean equals the literal distance to the frontier in the original problem. -/
theorem distance_compl_eq_frontier {n : ℕ} (Ω : Set (E n)) (ho : IsOpen Ω)
    (hproper : Ω ≠ univ) (x : E n) (hx : x ∈ Ω) :
    infDist x Ωᶜ = infDist x (frontier Ω) := by
  obtain ⟨y,hy,hdy⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hproper
  have hsub : frontier Ω ⊆ Ωᶜ := by
    intro z hz
    rw [ho.frontier_eq] at hz
    exact hz.2
  exact le_antisymm (infDist_le_infDist_of_subset hsub ⟨y,hy⟩)
    (by rw [hdy]; exact infDist_le_dist_of_mem hy)

/-- In a Euclidean space, the gradient norm is exactly the derivative operator norm. -/
theorem norm_gradient_eq_fderiv {n : ℕ} (f : E n → ℝ) (x : E n) :
    ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ (E n)).symm.norm_map _

/-- Literal frontier-distance source denominator. -/
def sourceMass {n : ℕ} (Ω : Set (E n)) (p : ℝ) (f : E n → ℝ) : ℝ :=
  ∫ x in Ω, (infDist x (frontier Ω)) ^ (-2 : ℝ) * |f x|^p

/-- Literal frontier-distance and gradient source numerator. -/
def sourceEnergy {n : ℕ} (Ω : Set (E n)) (p : ℝ) (f : E n → ℝ) : ℝ :=
  ∫ x in Ω, (infDist x (frontier Ω)) ^ (p-2) * ‖gradient f x‖^p

theorem sourceMass_eq {n : ℕ} (Ω : Set (E n)) (ho : IsOpen Ω)
    (hproper : Ω ≠ univ) (p : ℝ) (f : E n → ℝ) :
    sourceMass Ω p f = HardySmoothAdmissibility.hardyMass volume Ωᶜ p f := by
  unfold sourceMass HardySmoothAdmissibility.hardyMass HardySmoothAdmissibility.mass
  rw [compl_compl]
  apply setIntegral_congr_fun ho.measurableSet
  intro x hx
  dsimp only
  rw [← distance_compl_eq_frontier Ω ho hproper x hx, Real.norm_eq_abs]

theorem sourceEnergy_eq {n : ℕ} (Ω : Set (E n)) (ho : IsOpen Ω)
    (hproper : Ω ≠ univ) (p : ℝ) (f : E n → ℝ) :
    sourceEnergy Ω p f = HardySmoothAdmissibility.hardyEnergy volume Ωᶜ p f := by
  unfold sourceEnergy HardySmoothAdmissibility.hardyEnergy HardySmoothAdmissibility.energy
  rw [compl_compl]
  apply setIntegral_congr_fun ho.measurableSet
  intro x hx
  dsimp only
  rw [← distance_compl_eq_frontier Ω ho hproper x hx, norm_gradient_eq_fderiv]

/-- Source-style quotients over nonzero globally C¹ functions of compact support
inside Ω, using actual gradient and frontier distance. -/
def sourceConstant {n : ℕ} (Ω : Set (E n)) (p : ℝ) : ℝ :=
  sInf {c | ∃ f : E n → ℝ, (ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧ f ≠ 0) ∧
    c = sourceEnergy Ω p f / sourceMass Ω p f}

theorem sourceConstant_eq {n : ℕ} (Ω : Set (E n)) (ho : IsOpen Ω)
    (hproper : Ω ≠ univ) (p : ℝ) :
    sourceConstant Ω p = HardyQuotient.hardyConstant volume 1 Ωᶜ p := by
  unfold sourceConstant HardyQuotient.hardyConstant HardyQuotient.quotients HardyQuotient.Admissible
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq, compl_compl, WithTop.coe_one]
  simp_rw [sourceEnergy_eq Ω ho hproper p, sourceMass_eq Ω ho hproper p]

/-- The final theorem in the open-domain, frontier-distance, gradient form. -/
theorem avkhadiev_source_form {n : ℕ} (hn : 4 ≤ n) (p : ℝ) (hp : 1 ≤ p)
    (Ω : Set (E n)) (ho : IsOpen Ω) (hne : Ω.Nonempty) (hproper : Ω ≠ univ) :
    sourceConstant Ω p ≤ (((n:ℝ)-2)/p)^p := by
  rw [sourceConstant_eq Ω ho hproper p]
  exact HardyMain.avkhadiev_problem8_dimensions_ge_four hn p hp Ωᶜ ho.isClosed_compl
    (nonempty_compl.2 hproper) (by rwa [compl_compl])

end
end HardySourceCrosswalk

#print axioms HardySourceCrosswalk.hardyEnergy_integrable
#print axioms HardySourceCrosswalk.distance_compl_eq_frontier
#print axioms HardySourceCrosswalk.norm_gradient_eq_fderiv
#print axioms HardySourceCrosswalk.sourceMass_eq
#print axioms HardySourceCrosswalk.sourceEnergy_eq
#print axioms HardySourceCrosswalk.sourceConstant_eq
#print axioms HardySourceCrosswalk.avkhadiev_source_form

end AvkhadievHardyProblem8
