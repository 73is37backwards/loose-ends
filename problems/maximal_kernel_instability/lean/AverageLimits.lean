module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

@[expose] public section

set_option warningAsError true

open Filter MeasureTheory Topology
namespace KernelInstability

noncomputable def Avg (K f : ℝ → ℝ) (x r : ℝ) : ℝ :=
  ∫ y, K y * f (x-r*y)

/-- For an integrable unit-mass kernel, averages converge to the input at
a point of continuity, for every bounded measurable real input. -/
theorem avg_small (K f : ℝ → ℝ) (x M : ℝ)
    (hK : Integrable K) (hmass : ∫ y, K y = 1)
    (hf : Measurable f) (hbound : ∀ y, ‖f y‖ ≤ M)
    (hc : ContinuousAt f x) :
    Tendsto (Avg K f x) (𝓝 (0 : ℝ)) (𝓝 (f x)) := by
  have hdom : Integrable (fun y : ℝ => M * ‖K y‖) := hK.norm.const_mul M
  have hm : ∀ r : ℝ, AEStronglyMeasurable (fun y : ℝ => K y * f (x-r*y)) := by
    intro r
    have hh : Continuous (fun y : ℝ => x-r*y) := by fun_prop
    exact hK.aestronglyMeasurable.mul (hf.comp hh.measurable).aestronglyMeasurable
  have hb : ∀ r : ℝ, ∀ᵐ y : ℝ, ‖K y * f (x-r*y)‖ ≤ M * ‖K y‖ := by
    intro r
    filter_upwards with y
    rw [norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg _)
  have hl : ∀ᵐ y : ℝ, Tendsto (fun r : ℝ => K y * f (x-r*y)) (𝓝 (0 : ℝ))
      (𝓝 (K y * f x)) := by
    filter_upwards with y
    have ht : Tendsto (fun r : ℝ => x-r*y) (𝓝 (0 : ℝ)) (𝓝 x) := by
      have hh : Continuous (fun r : ℝ => x-r*y) := by fun_prop
      simpa using hh.continuousAt (x := (0 : ℝ)).tendsto
    exact tendsto_const_nhds.mul (hc.tendsto.comp ht)
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (l := 𝓝 (0 : ℝ))
    (F := fun r y : ℝ => K y * f (x-r*y))
    (f := fun y : ℝ => K y * f x)
    (fun y => M * ‖K y‖) (Eventually.of_forall hm) (Eventually.of_forall hb) hdom hl
  have hi : (∫ y, K y * f x) = f x := by rw [integral_mul_const, hmass, one_mul]
  rw [hi] at h
  exact h

/-- At scales tending to infinity, a compactly supported bounded measurable
input has average tending to zero for every integrable Lebesgue kernel. -/
theorem avg_large (K f : ℝ → ℝ) (x M T : ℝ)
    (hK : Integrable K) (hf : Measurable f) (hbound : ∀ y, ‖f y‖ ≤ M)
    (hcompact : ∀ y, T < |y| → f y = 0) :
    Tendsto (Avg K f x) atTop (𝓝 0) := by
  have hdom : Integrable (fun y : ℝ => M * ‖K y‖) := hK.norm.const_mul M
  have hm : ∀ r : ℝ, AEStronglyMeasurable (fun y : ℝ => K y * f (x-r*y)) := by
    intro r
    have hh : Continuous (fun y : ℝ => x-r*y) := by fun_prop
    exact hK.aestronglyMeasurable.mul (hf.comp hh.measurable).aestronglyMeasurable
  have hb : ∀ r : ℝ, ∀ᵐ y : ℝ, ‖K y * f (x-r*y)‖ ≤ M * ‖K y‖ := by
    intro r
    filter_upwards with y
    rw [norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg _)
  have hl : ∀ᵐ y : ℝ, Tendsto (fun r : ℝ => K y * f (x-r*y)) atTop (𝓝 0) := by
    filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with y hy
    have hpos : 0 < |y| := abs_pos.mpr hy
    have hz : (fun r : ℝ => K y * f (x-r*y)) =ᶠ[atTop] (fun _ => 0) := by
      filter_upwards [eventually_gt_atTop (max 0 ((|x|+T)/|y|))] with r hr
      have hr0 : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
      have hr1 : (|x|+T)/|y| < r := lt_of_le_of_lt (le_max_right _ _) hr
      have hr2 : |x|+T < r*|y| := (div_lt_iff₀ hpos).mp hr1
      have htri : r*|y| ≤ |x-r*y|+|x| := by
        have h := abs_add_le (r*y-x) x
        rw [sub_add_cancel, abs_mul, abs_of_nonneg hr0.le, abs_sub_comm (r*y) x] at h
        exact h
      rw [hcompact _ (by linarith), mul_zero]
    exact tendsto_const_nhds.congr' hz.symm
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (l := (atTop : Filter ℝ))
    (F := fun r y : ℝ => K y * f (x-r*y))
    (f := fun _ : ℝ => (0 : ℝ))
    (fun y => M * ‖K y‖) (Eventually.of_forall hm) (Eventually.of_forall hb) hdom hl
  change Tendsto (fun r : ℝ => ∫ y, K y * f (x-r*y)) atTop (𝓝 0)
  simpa only [integral_zero] using h


end KernelInstability
