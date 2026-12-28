module
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory Filter Topology
namespace HardyMollifierDCT
noncomputable section

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
variable {μ : Measure X}

/-- Weighted convergence of bounded approximations in a finite measure space.
The domination bound is the actual constant C*B^p. No convergence of integrals
is assumed. Measurability and a.e. convergence are the smoothing inputs. -/
theorem weighted_rpow_DCT [IsFiniteMeasure μ]
    (W : X → ℝ) (F : ℕ → X → E) (f : X → E) (p B C : ℝ)
    (hp : 0 < p) (hB : 0 ≤ B)
    (hW : AEStronglyMeasurable W μ)
    (hF : ∀ i, AEStronglyMeasurable (F i) μ)
    (hWbound : ∀ᵐ x ∂μ, 0 ≤ W x ∧ W x ≤ C)
    (hFbound : ∀ i, ∀ᵐ x ∂μ, ‖F i x‖ ≤ B)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) atTop (𝓝 (f x))) :
    Tendsto (fun i => ∫ x, W x * ‖F i x‖^p ∂μ) atTop
      (𝓝 (∫ x, W x * ‖f x‖^p ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ : X => C*B^p) ?_ (integrable_const _) ?_ ?_
  · intro i
    exact hW.mul ((Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable (hF i).norm)
  · intro i
    filter_upwards [hWbound, hFbound i] with x hx hfx
    have hb := Real.rpow_nonneg hB p
    have hfx' := Real.rpow_le_rpow (norm_nonneg _) hfx hp.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1 (Real.rpow_nonneg (norm_nonneg _) _))]
    exact mul_le_mul hx.2 hfx' (Real.rpow_nonneg (norm_nonneg _) _) (hx.1.trans hx.2)
  · filter_upwards [hconv] with x hx
    exact (tendsto_const_nhds (x := W x)).mul (hx.norm.rpow_const (Or.inr hp.le))

/-- A function vanishing outside a fixed compact-support set has the same
weighted integral over the ambient measure as over the restricted measure. -/
theorem weighted_integral_eq_restrict (W : X → ℝ) (f : X → E) (K : Set X) (p : ℝ)
    (hp : 0 < p) (hzero : ∀ᵐ x ∂μ, x ∉ K → f x = 0) :
    (∫ x in K, W x * ‖f x‖^p ∂μ) = ∫ x, W x * ‖f x‖^p ∂μ := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [hzero] with x hx hK
  rw [hx hK, norm_zero, Real.zero_rpow hp.ne', mul_zero]

/-- Weighted DCT on any fixed finite-measure support set, with the original
ambient integral (e.g. volume restricted to an open domain) as conclusion.
Neither the approximants nor their limit need be bounded outside K: they vanish
there a.e., and the restriction lemma removes those points. -/
theorem weighted_rpow_DCT_support (K : Set X) [IsFiniteMeasure (μ.restrict K)]
    (W : X → ℝ) (F : ℕ → X → E) (f : X → E) (p B C : ℝ)
    (hp : 0 < p) (hB : 0 ≤ B)
    (hW : AEStronglyMeasurable W (μ.restrict K))
    (hF : ∀ i, AEStronglyMeasurable (F i) (μ.restrict K))
    (hWbound : ∀ᵐ x ∂μ.restrict K, 0 ≤ W x ∧ W x ≤ C)
    (hFbound : ∀ i, ∀ᵐ x ∂μ.restrict K, ‖F i x‖ ≤ B)
    (hconv : ∀ᵐ x ∂μ.restrict K, Tendsto (fun i => F i x) atTop (𝓝 (f x)))
    (hFzero : ∀ i, ∀ᵐ x ∂μ, x ∉ K → F i x = 0)
    (hfzero : ∀ᵐ x ∂μ, x ∉ K → f x = 0) :
    Tendsto (fun i => ∫ x, W x * ‖F i x‖^p ∂μ) atTop
      (𝓝 (∫ x, W x * ‖f x‖^p ∂μ)) := by
  have h := weighted_rpow_DCT (μ := μ.restrict K) W F f p B C hp hB hW hF hWbound hFbound hconv
  have heq : (fun i => ∫ x in K, W x * ‖F i x‖^p ∂μ) =
      (fun i => ∫ x, W x * ‖F i x‖^p ∂μ) :=
    funext (fun i => weighted_integral_eq_restrict W (F i) K p hp (hFzero i))
  rw [heq, weighted_integral_eq_restrict W f K p hp hfzero] at h
  exact h

/-- Passing the weighted Hardy inequality to a nonsmooth limit when both
numerator and denominator converge. No nonzero assumption is needed to pass
the inequality before taking quotients. -/
theorem hardy_inequality_of_integral_limits (c : ℝ) (M G : ℕ → ℝ) (m g : ℝ)
    (hM : Tendsto M atTop (𝓝 m)) (hG : Tendsto G atTop (𝓝 g))
    (hineq : ∀ᶠ i in atTop, c * M i ≤ G i) : c * m ≤ g := by
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := c)).mul hM) hG hineq

#print axioms weighted_rpow_DCT
#print axioms weighted_integral_eq_restrict
#print axioms weighted_rpow_DCT_support
#print axioms hardy_inequality_of_integral_limits
end
end HardyMollifierDCT

end AvkhadievHardyProblem8
