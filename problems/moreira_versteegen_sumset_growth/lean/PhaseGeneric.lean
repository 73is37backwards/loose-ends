module
public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

namespace MoreiraVersteegenGrowth
open Finset Filter Topology MeasureTheory
open scoped BigOperators BoundedContinuousFunction

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Average over a finite set of integer orbit times. -/
noncomputable def prefixAverage (F : Finset ℤ) (v : ℤ → ℝ) : ℝ := (∑ t ∈ F, v t) / (F.card : ℝ)

/-- Weak genericity along the specified finite sets of integer times. -/
def Generic (T : ℤ → X → X) (w : X) (F : ℕ → Finset ℤ) (μ : Measure X) : Prop :=
  ∀ f : X →ᵇ ℝ, Tendsto (fun n => prefixAverage (F n) fun t => f (T t w)) atTop
    (𝓝 (∫ x, f x ∂μ))

omit [BorelSpace X] in
lemma generic_comp {T : ℤ → X → X} {w : X} {F : ℕ → Finset ℤ}
    {μ : Measure X} (hg : Generic T w F μ) {σ : ℕ → ℕ}
    (hσ : StrictMono σ) : Generic T w (F ∘ σ) μ := by
  intro f
  exact (hg f).comp hσ.tendsto_atTop

/-- Continuous equivariant maps preserve genericity along exactly the same times. -/
theorem generic_map {T : ℤ → X → X} {S : ℤ → Y → Y}
    {w : X} {F : ℕ → Finset ℤ} {μ : Measure X}
    (hgen : Generic T w F μ) (p : X → Y) (hp : Continuous p)
    (heq : ∀ t x, p (T t x) = S t (p x)) :
    Generic S (p w) F (Measure.map p μ) := by
  intro f
  have hh := hgen (f.compContinuous ⟨p,hp⟩)
  rw [integral_map hp.aemeasurable f.continuous.aestronglyMeasurable]
  simpa only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, heq] using hh

lemma abs_avg_sub_le (F : Finset ℤ) (hF : F.Nonempty) (a b : ℤ → ℝ)
    (c : ℝ) (_hc : 0 ≤ c) (hab : ∀ t ∈ F, |a t - b t| ≤ c) :
    |prefixAverage F a - prefixAverage F b| ≤ c := by
  have hcard : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  rw [prefixAverage, prefixAverage, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcard]
  apply (div_le_iff₀ hcard).2
  calc
    |∑ t ∈ F, (a t - b t)| ≤ ∑ t ∈ F, |a t - b t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ F, c := Finset.sum_le_sum hab
    _ = c * F.card := by simp [mul_comm]

lemma abs_integral_sub_le_dist (μ : Measure X) [IsProbabilityMeasure μ]
    (f g : X →ᵇ ℝ) :
    |(∫ x, f x ∂μ) - (∫ x, g x ∂μ)| ≤ dist f g := by
  rw [← integral_sub (f.integrable (μ := μ)) (g.integrable (μ := μ)), ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun x => f x - g x) (C := dist f g)
    (Eventually.of_forall fun x => by
      rw [← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist x)
  simpa using h

/-- Uniformly dense countably many tests suffice to establish full genericity.
The density hypothesis is just separability of the bounded continuous functions. -/
theorem generic_of_dense_tests {T : ℤ → X → X} {w : X} {F : ℕ → Finset ℤ}
    {μ : Measure X} [IsProbabilityMeasure μ] (hF : ∀ n, (F n).Nonempty)
    (tests : ℕ → X →ᵇ ℝ) (hdense : DenseRange tests)
    (hgen : ∀ j, Tendsto (fun n => prefixAverage (F n) fun t => tests j (T t w)) atTop
      (𝓝 (∫ x, tests j x ∂μ))) : Generic T w F μ := by
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j,hj⟩ := hdense.exists_dist_lt f (show 0 < ε / 3 by positivity)
  have he := (Metric.tendsto_atTop.mp (hgen j)) (ε / 3) (by positivity)
  obtain ⟨N,hN⟩ := he
  refine ⟨N,?_⟩
  intro n hn
  have hf : dist f (tests j) < ε / 3 := by
    simpa [dist_comm] using hj
  have hAvg : dist (prefixAverage (F n) fun t => f (T t w))
      (prefixAverage (F n) fun t => tests j (T t w)) ≤ dist f (tests j) := by
    rw [Real.dist_eq]
    exact abs_avg_sub_le (F n) (hF n) _ _ _ dist_nonneg fun t _ => by
      rw [← Real.dist_eq]
      exact BoundedContinuousFunction.dist_coe_le_dist (T t w)
  have hInt : dist (∫ x, tests j x ∂μ) (∫ x, f x ∂μ) ≤ dist f (tests j) := by
    rw [dist_comm (∫ x, tests j x ∂μ), Real.dist_eq]
    exact abs_integral_sub_le_dist μ f (tests j)
  calc
    dist _ _ ≤ dist (prefixAverage (F n) fun t => f (T t w))
        (prefixAverage (F n) fun t => tests j (T t w)) +
        dist (prefixAverage (F n) fun t => tests j (T t w)) (∫ x, f x ∂μ) :=
      dist_triangle _ _ _
    _ ≤ dist (prefixAverage (F n) fun t => f (T t w))
        (prefixAverage (F n) fun t => tests j (T t w)) +
        (dist (prefixAverage (F n) fun t => tests j (T t w)) (∫ x, tests j x ∂μ) +
          dist (∫ x, tests j x ∂μ) (∫ x, f x ∂μ)) := by
      gcongr
      exact dist_triangle _ _ _
    _ < ε := by linarith [hN n hn]

end MoreiraVersteegenGrowth
