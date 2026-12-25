module

public import problems.steinerberger_sphere_sequence.lean.Support.ShapeComparison
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]

/-- Variance of the actual distance of two independent copies with a unit-mass
law and zero barycenter; both moments and the variance are Lebesgue integrals. -/
theorem centered_pair_variance (ρ : Measure E) [IsProbabilityMeasure ρ]
    (h2 : Integrable (fun x : E => ‖x‖^2) ρ) (h0 : ∫ x : E, x ∂ρ = 0) :
    variance (fun w : E × E => dist w.1 w.2) (ρ.prod ρ) =
      2 * (∫ x, ‖x‖^2 ∂ρ) - (∫ x, ∫ y, dist x y ∂ρ ∂ρ)^2 := by
  have hid : MemLp (fun x : E => x) 2 ρ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr h2
  have hi : Integrable (fun x : E => x) ρ := hid.integrable (by norm_num)
  have hi0 := hi.norm
  have hi1 : Integrable (fun w : E × E => ‖w.1-w.2‖) (ρ.prod ρ) :=
    ((hi0.comp_fst ρ).add (hi0.comp_snd ρ)).mono' (by fun_prop)
      (ae_of_all _ fun w => by simpa using norm_sub_le w.1 w.2)
  have hi2 : Integrable (fun w : E × E => ‖w.1-w.2‖^2) (ρ.prod ρ) := by
    refine (((h2.comp_fst ρ).add (h2.comp_snd ρ)).const_mul 2).mono'
      (by fun_prop) (ae_of_all _ fun w => ?_)
    change ‖‖w.1-w.2‖^2‖ ≤ 2*(‖w.1‖^2 + ‖w.2‖^2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hh := (sq_le_sq₀ (norm_nonneg (w.1-w.2)) (add_nonneg (norm_nonneg w.1) (norm_nonneg w.2))).mpr
      (norm_sub_le w.1 w.2)
    nlinarith only [hh,sq_nonneg (‖w.1‖-‖w.2‖)]
  have row (x : E) : (∫ y : E, ‖x-y‖^2 ∂ρ) = ‖x‖^2 + ∫ y : E, ‖y‖^2 ∂ρ := by
    simp_rw [norm_sub_sq_real]
    have ip : Integrable (fun y : E => 2 * ⟪x,y⟫) ρ := (hi.const_inner x).const_mul 2
    have it : Integrable (fun y : E => ‖x‖^2 - 2*⟪x,y⟫) ρ := (integrable_const _).sub ip
    rw [integral_add it h2,integral_sub (integrable_const _) ip,integral_const_mul,integral_inner hi x,h0]
    simp
  simp_rw [dist_eq_norm]
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq (by fun_prop)).mpr hi2)]
  change (∫ w : E × E, ‖w.1-w.2‖^2 ∂ρ.prod ρ) -
    (∫ w : E × E, ‖w.1-w.2‖ ∂ρ.prod ρ)^2 = _
  rw [integral_prod _ hi2, integral_prod _ hi1]
  simp_rw [row,integral_add h2 (integrable_const _)]
  simp; ring

end DistanceVariance
#print axioms DistanceVariance.centered_pair_variance
