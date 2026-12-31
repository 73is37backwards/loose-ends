module

public import problems.degiorgi_cartesian_area.lean.VariationalBasic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory
open scoped ENNReal InnerProductSpace

instance ballMeasure_finite {n : ℕ} (c : DomainPoint n) (R : ℝ) :
    IsFiniteMeasure (ballMeasure c R) := by
  rw [ballMeasure, isFiniteMeasure_restrict]
  exact measure_ball_lt_top.ne

theorem ae_mem_ball {n : ℕ} (c : DomainPoint n) (R : ℝ) :
    ∀ᵐ x ∂ballMeasure c R, x ∈ domainBall c R :=
  ae_restrict_mem Metric.isOpen_ball.measurableSet

/-- Weak-gradient identities do not depend on the chosen almost-everywhere representatives. -/
theorem WeakGrad.congr_ae {n k : ℕ} {c : DomainPoint n} {R : ℝ}
    {u v : DomainPoint n → TargetPoint k} {a b : DomainPoint n → AreaMat n k}
    (h : WeakGrad c R u a) (hu : u =ᵐ[ballMeasure c R] v)
    (ha : a =ᵐ[ballMeasure c R] b) : WeakGrad c R v b := by
  intro i j φ hφ
  have e₁ : (fun x => u x i * fderiv ℝ φ x (PiLp.single 2 j 1)) =ᵐ[ballMeasure c R] (fun x => v x i * fderiv ℝ φ x (PiLp.single 2 j 1)) := hu.mono fun x hx => by simp only [hx]
  have e₂ : (fun x => a x (i,j) * φ x) =ᵐ[ballMeasure c R] (fun x => b x (i,j) * φ x) := ha.mono fun x hx => by simp only [hx]
  rw [← integral_congr_ae e₁, ← integral_congr_ae e₂]
  exact h i j φ hφ

theorem W1.congr_ae {n k : ℕ} {c : DomainPoint n} {R : ℝ} {p : ℝ≥0∞}
    {u v : SobolevField n k} (h : W1 c R p u)
    (hu : u.value =ᵐ[ballMeasure c R] v.value) (hg : u.grad =ᵐ[ballMeasure c R] v.grad) :
    W1 c R p v := by
  exact ⟨h.1.ae_eq hu, h.2.1.ae_eq hg, h.2.2.congr_ae hu hg⟩

/-- Component evaluation preserves integrability. -/
theorem integrable_coord {n : ℕ} {ι : Type*} [Fintype ι]
    {c : DomainPoint n} {R : ℝ} {f : DomainPoint n → EuclideanSpace ℝ ι}
    (h : Integrable f (ballMeasure c R)) (i : ι) :
    Integrable (fun x => f x i) (ballMeasure c R) := by
  apply h.norm.mono'
  · exact (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp_aestronglyMeasurable h.1
  · exact Filter.Eventually.of_forall fun x => PiLp.norm_apply_le (f x) i

/-- A continuous coefficient on Euclidean space is bounded on the ball;
therefore a product against an integrable scalar field is integrable. -/
theorem integrable_mul_continuous {n : ℕ} {c : DomainPoint n} {R : ℝ}
    {f φ : DomainPoint n → ℝ} (hf : Integrable f (ballMeasure c R)) (hφ : Continuous φ) :
    Integrable (fun x => f x * φ x) (ballMeasure c R) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hφ.continuousOn
  exact hf.mul_bdd hφ.aestronglyMeasurable ((ae_mem_ball c R).mono fun x hx =>
    hC x (Metric.ball_subset_closedBall hx))

def SobolevField.sub {n k : ℕ} (u v : SobolevField n k) : SobolevField n k :=
  ⟨u.value - v.value, u.grad - v.grad⟩

@[simp] theorem SobolevField.sub_value {n k : ℕ} (u v : SobolevField n k) (x : DomainPoint n) :
    (u.sub v).value x = u.value x - v.value x := rfl
@[simp] theorem SobolevField.sub_grad {n k : ℕ} (u v : SobolevField n k) (x : DomainPoint n) :
    (u.sub v).grad x = u.grad x - v.grad x := rfl

/-- Linearity of the concrete weak gradient; all test integrals are integrable. -/
theorem W1.sub {n k : ℕ} {c : DomainPoint n} {R : ℝ} {p : ℝ≥0∞}
    {u v : SobolevField n k} (hp : 1 ≤ p) (hu : W1 c R p u) (hv : W1 c R p v) :
    W1 c R p (u.sub v) := by
  refine ⟨hu.1.sub hv.1, hu.2.1.sub hv.2.1, ?_⟩
  intro i j φ hφ
  let dφ := fun x => fderiv ℝ φ x (PiLp.single 2 j 1)
  have hd : Continuous dφ := (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφc : Continuous φ := hφ.1.continuous
  have Iu := integrable_mul_continuous (integrable_coord (hu.1.integrable hp) i) hd
  have Iv := integrable_mul_continuous (integrable_coord (hv.1.integrable hp) i) hd
  have Ju := integrable_mul_continuous (integrable_coord (hu.2.1.integrable hp) (i,j)) hφc
  have Jv := integrable_mul_continuous (integrable_coord (hv.2.1.integrable hp) (i,j)) hφc
  change (∫ x, ((u.value x) i - (v.value x) i) * dφ x ∂ballMeasure c R) =
    -(∫ x, ((u.grad x) (i,j) - (v.grad x) (i,j)) * φ x ∂ballMeasure c R)
  simp only [sub_mul, integral_sub Iu Iv, integral_sub Ju Jv]
  rw [hu.2.2 i j φ hφ, hv.2.2 i j φ hφ]
  ring

/-- The zero field belongs to every Sobolev class under consideration. -/
def SobolevField.zero (n k : ℕ) : SobolevField n k := ⟨0,0⟩

theorem W1.zero {n k : ℕ} (c : DomainPoint n) (R : ℝ) (p : ℝ≥0∞) :
    W1 c R p (SobolevField.zero n k) := by
  refine ⟨MemLp.zero, MemLp.zero, ?_⟩
  intro i j φ hφ
  simp [SobolevField.zero]

end DeGiorgiCartesian
