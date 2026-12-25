module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace DistanceVariance.ProjectionAveraging
open MeasureTheory Set

variable {A : Type*} [MeasurableSpace A] (μ : Measure A)

/-- A positive average of concave kernels is concave. The parameter law
need not be a probability law. -/
theorem integral_concave {F : A → ℝ → ℝ}
    (hF : ∀ a, ConcaveOn ℝ (Ici 0) (F a))
    (hI : ∀ t, 0 ≤ t → Integrable (fun a => F a t) μ)
    {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ (Ici 0) (fun t => c*(∫ a, F a t ∂μ)) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy p q hp hq hpq
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have H := integral_mono ((hI x hx).const_mul p |>.add ((hI y hy).const_mul q))
    (hI (p*x+q*y) (by positivity)) (fun a => (hF a).2 hx hy hp hq hpq)
  change ∫ a, (p*F a x + q*F a y) ∂μ ≤ _ at H
  rw [integral_add ((hI x hx).const_mul p) ((hI y hy).const_mul q),
    integral_const_mul, integral_const_mul] at H
  simp only [smul_eq_mul] at *
  nlinarith only [mul_le_mul_of_nonneg_left H hc]

/-- A positive measure of strict chord inequalities suffices for strict
concavity of the average, even if individual kernels have flat intervals. -/
theorem integral_strict_concave {F : A → ℝ → ℝ}
    (hF : ∀ a, ConcaveOn ℝ (Ici 0) (F a))
    (hI : ∀ t, 0 ≤ t → Integrable (fun a => F a t) μ)
    (hstrict : ∀ x y, 0 ≤ x → x < y → ∀ p q, 0 < p → 0 < q → p+q=1 →
      0 < μ {a | p*F a x + q*F a y < F a (p*x+q*y)})
    {c : ℝ} (hc : 0 < c) :
    StrictConcaveOn ℝ (Ici 0) (fun t => c*(∫ a, F a t ∂μ)) := by
  apply LinearOrder.strictConcaveOn_of_lt (convex_Ici _)
  intro x hx y hy hxy p q hp hq hpq
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  let g : A → ℝ := fun a => F a (p*x+q*y)-(p*F a x+q*F a y)
  have hg : 0 ≤ g := by
    intro a; apply sub_nonneg.mpr
    exact (hF a).2 hx hy hp.le hq.le hpq
  have hI' : Integrable g μ := (hI _ (by positivity)).sub
    (((hI x hx).const_mul p).add ((hI y hy).const_mul q))
  have hs : {a | p*F a x+q*F a y < F a (p*x+q*y)} ⊆ Function.support g := by
    intro a ha
    exact ne_of_gt (sub_pos.mpr ha)
  have H := (integral_pos_iff_support_of_nonneg hg hI').mpr
    ((hstrict x y hx hxy p q hp hq hpq).trans_le (measure_mono hs))
  change 0 < ∫ a, (fun a => F a (p*x+q*y)) a - ((fun a => p*F a x)+(fun a => q*F a y)) a ∂μ at H
  rw [integral_sub (hI _ (by positivity)) (((hI x hx).const_mul p).add ((hI y hy).const_mul q)),
    ] at H
  change 0 < (∫ a, F a (p*x+q*y) ∂μ) - (∫ a, p*F a x+q*F a y ∂μ) at H
  rw [integral_add ((hI x hx).const_mul p) ((hI y hy).const_mul q),
    integral_const_mul, integral_const_mul] at H
  simp only [smul_eq_mul]
  nlinarith only [mul_pos hc H]

end DistanceVariance.ProjectionAveraging
#print axioms DistanceVariance.ProjectionAveraging.integral_concave
#print axioms DistanceVariance.ProjectionAveraging.integral_strict_concave
