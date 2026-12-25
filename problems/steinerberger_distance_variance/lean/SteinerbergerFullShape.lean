module

public import problems.steinerberger_distance_variance.lean.SteinerbergerShape
public import problems.steinerberger_distance_variance.lean.CavityThreshold
public import problems.steinerberger_distance_variance.lean.KernelLower

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory Metric DistanceVariance.AnnulusMoments

/-- A direct verified proof of Lavault's earlier strict comparison: the round ball
of radius one loses to an equal-volume spherical annulus, in every dimension ≥ 5.
The proof uses an actual finite-volume exchange, not a formal first variation. -/
theorem lavault_small_cavity (d : ℕ) (hd : 5 ≤ d) :
    ∃ r : ℝ, 0<r ∧ normalizedDistanceVariance
      (band (E:=EuclideanSpace ℝ (Fin d)) r ((1+r^d)^((d:ℝ)⁻¹))) <
      normalizedDistanceVariance (closedBall (0:EuclideanSpace ℝ (Fin d)) 1) := by
  let : NeZero d := ⟨by omega⟩
  let E := EuclideanSpace ℝ (Fin d)
  have hdim : dimension E = d := finrank_euclideanSpace_fin
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  let e := ‖x‖⁻¹ • x
  have he : ‖e‖=1 := norm_smul_inv_norm (𝕜:=ℝ) hx
  have H := Cavity.cavity_of_quartic_kernel (E:=E) (by omega) e he (fun q hq hq1 => by
    have hh := KernelLower.actual_kernel_lower_unit (d-3) (by omega)
      (by change dimension E = _; omega) e he q hq hq1
    have : NeZero ((volume:Measure E).toSphere) := ⟨Measure.toSphere_ne_zero _⟩
    have hpos : 0<(volume:Measure E).toSphere.real univ := measureReal_univ_pos
    have H' := (le_div_iff₀ hpos).mp hh
    have swap := sphericalKernel_swap e he 1 (q^2)
    simp only [Real.sqrt_sq hq, Real.sqrt_one, one_smul] at swap
    rw [swap] at H'
    convert H' using 1; ring)
  simpa only [hdim,radius] using H

/-- Full global shape classification in dimensions ≥5, with no external hypotheses.
Every fixed positive volume admits a minimizer of the extended variance among all
Lebesgue-measurable domains; every minimizer is a translate of a genuine spherical
annulus up to a null set. In particular no convex set represents any minimizer. -/
theorem steinerberger_annulus_unconditional (d : ℕ) (hd : 5 ≤ d) (v : ℝ) (hv : 0 < v) :
    (∃ S : Set (EuclideanSpace ℝ (Fin d)), volume S = ENNReal.ofReal v ∧ IsLebesgueMinimizer S) ∧
    ∀ S : Set (EuclideanSpace ℝ (Fin d)), IsLebesgueMinimizer S →
      ∃ z : EuclideanSpace ℝ (Fin d), ∃ a b : ℝ, 0 < a ∧ a < b ∧
        (translateDomain S z =ᵐ[volume] radialBand a b) ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → ¬ K =ᵐ[volume] S :=
  steinerberger_annulus d hd v hv (lavault_small_cavity d hd)

end DistanceVariance
#print axioms DistanceVariance.lavault_small_cavity
#print axioms DistanceVariance.steinerberger_annulus_unconditional
