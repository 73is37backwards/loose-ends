module

public import problems.degiorgi_cartesian_area.lean.VariationalDirectMethod
public import problems.degiorgi_cartesian_area.lean.VariationalMeanZero
public import problems.degiorgi_cartesian_area.lean.NeumannPicardDensity

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace

theorem gradient_surrogate_continuous {n k : ℕ} {F : AreaMat n k → ℝ}
    (hF : ContDiff ℝ 2 F) : Continuous (gradient F) := by
  have he : gradient F = (fun A => gradient F A - A) + id := by
    funext A; simp
  rw [he]
  exact (gradient_excess_contDiff hF).continuous.add continuous_id

theorem gradient_surrogate_lip {n k : ℕ} {F : AreaMat n k → ℝ} {η : NNReal}
    (h : LipschitzWith η (fun A => gradient F A - A)) :
    ∀ A B, ‖gradient F A - gradient F B‖ ≤ (1+(η : ℝ))*‖A-B‖ := by
  intro A B
  have he : gradient F A - gradient F B =
      (gradient F A - A - (gradient F B - B)) + (A-B) := by abel
  rw [he]
  calc
    _ ≤ ‖gradient F A - A - (gradient F B - B)‖ + ‖A-B‖ := norm_add_le _ _
    _ ≤ (η : ℝ)*‖A-B‖ + ‖A-B‖ := add_le_add (h.norm_sub_le A B) le_rfl
    _ = _ := by ring

/-- Obtain a regular surrogate solution with actual weak and strong equations
and amplitude bound. Its gradient has not yet been bounded: that is the uniform
boundary/interior estimate supplied by the separate analytic bootstrap. -/
theorem regularized_state_of_min {n k : ℕ} (hIBP : ClassicalIBPInput n k)
    {p : ℝ≥0∞} {C : ℝ} (I : NeumannInputs n k p C) (hC : 0 ≤ C)
    {c : DomainPoint n} {R ε σ : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (F : AreaMat n k → ℝ) (η : NNReal) (hF : ContDiff ℝ 2 F)
    (hInv : AreaInvariant F) (hFn : ∀ P, 0 ≤ F P)
    (hPert : LipschitzWith η (fun A => gradient F A-A))
    (hη : (η : ℝ) < 1) (hCe : C * ((n:ℝ)*η) ≤ 1/2)
    {g : DomainPoint n → TargetPoint k} (hg : AEStronglyMeasurable g (ballMeasure c R))
    (hgb : ∀ᵐ x ∂ballMeasure c R, ‖g x‖ ≤ σ)
    (u : SobolevField n k) (hu : W1 c R 2 u) (hub : ∀ x, ‖u.value x‖ ≤ σ)
    (hmin : ∀ v : SobolevField n k, W1 c R 2 v →
      regularizedCost c R ε F g u ≤ regularizedCost c R ε F g v) :
    ∃ (v : SobolevField n k) (H : DomainPoint n → HessMat n k),
      NeumannState c R p v H ∧
      normP c R p H ≤ 2*C*normP c R p (fun _ : DomainPoint n => (1 : ℝ)) ∧
      WeakEuler c R (gradient F) v (fun x => fidelityGradient ε (v.value x) (g x)) ∧
      (∀ᵐ x ∂ballMeasure c R, ‖tensorTrace (H x)‖ ≤ 1 + ((n:ℝ)*η)*‖H x‖) ∧
      (∀ x ∈ Metric.closedBall c R, ‖v.value x‖ ≤ σ) := by
  have hDiff : ∀ A, HasFDerivAt F (innerSL ℝ (gradient F A)) A :=
    fun A => ((hF.differentiable (by norm_num)) A).hasGradientAt.hasFDerivAt
  have hgI := (MemLp.of_bound (p := 2) hg σ hgb).integrable (by norm_num)
  let h := fun x => fidelityGradient ε (u.value x) (g x)
  have hh : MemLp h 2 (ballMeasure c R) := fidelityGradient_memLp hε hu.1.aestronglyMeasurable hg
  have hhP : ∀ᵐ x ∂ballMeasure c R, ‖h x‖ ≤ 1 :=
    Filter.Eventually.of_forall fun x => fidelityGradient_norm_le hε _ _
  have hEuler := weakEuler_of_global_min hε (by positivity : 0 ≤ 1 + (η:ℝ)) hFn
    (gradient_surrogate_continuous hF) hDiff (gradient_surrogate_lip hPert) hgI u hu hmin
  have hMean := weakEuler_meanZero hIBP hR (hh.integrable (by norm_num)) hEuler
  obtain ⟨v,H,hv,hval,hgrad,hH,hE,hStrong,hvB⟩ := neumann_picard_density I hC c R hR u hu h
    hh.aestronglyMeasurable hMean hhP F η hF hInv hPert hη hCe hEuler σ (Filter.Eventually.of_forall hub)
  have hnorm : normP c R p h ≤ normP c R p (fun _ : DomainPoint n => (1 : ℝ)) := by
    change lpNorm (ballMeasure c R) p h ≤ lpNorm (ballMeasure c R) p (fun _ : DomainPoint n => (1 : ℝ))
    simpa using lpNorm_le_mul (p := p) (μ := ballMeasure c R) (by norm_num : 0 ≤ (1 : ℝ))
      hh.aestronglyMeasurable (memLp_const (1 : ℝ)) (by simpa using hhP)
  refine ⟨v,H,hv,hH.trans (mul_le_mul_of_nonneg_left hnorm (by positivity)),?_,hStrong,hvB⟩
  intro φ hφ
  rw [← hE φ hφ]
  apply integral_congr_ae
  filter_upwards [hval] with x hx
  simp [h, hx]

end DeGiorgiCartesian
