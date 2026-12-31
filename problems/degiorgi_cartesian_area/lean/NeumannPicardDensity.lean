module

public import problems.degiorgi_cartesian_area.lean.NeumannPicardClosure
public import problems.degiorgi_cartesian_area.lean.ReflectionClipping
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory Filter InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Matrix BigOperators

/-- The matrix-coordinate and Euclidean-space forms of normal annihilation
are exactly equivalent. -/
theorem matVec_zero_iff {n k : ℕ} (A : AreaMat n k) (ν : DomainPoint n) :
    matVec A ν = 0 ↔ areaMatrix A *ᵥ (fun j => ν j) = 0 := by
  constructor
  · intro h
    funext i
    have e := congrArg (fun z : TargetPoint k => z i) h
    exact e
  · intro h
    ext i
    exact congrFun h i

theorem gradient_excess_contDiff {n k : ℕ} {F : AreaMat n k → ℝ}
    (hF : ContDiff ℝ 2 F) : ContDiff ℝ 1 (fun A => gradient F A-A) := by
  have h2 : (1+1 : WithTop ℕ∞) = 2 := by decide
  have hd : ContDiff ℝ 1 (fderiv ℝ F) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1+1) F by rw [h2]; exact hF)).2.2
  have hG : ContDiff ℝ 1 (gradient F) := by
    change ContDiff ℝ 1 (fun A => (toDual ℝ (AreaMat n k)).symm (fderiv ℝ F A))
    exact (toDual ℝ (AreaMat n k)).symm.contDiff.comp hd
  exact hG.sub contDiff_id

/-- The normal compatibility of the actual excess gradient of the density
follows from its right-reflection invariance, not from a guessed boundary
condition of the nonlinear solution. -/
theorem gradient_excess_normal_zero {n k : ℕ} {F : AreaMat n k → ℝ}
    (hF : ContDiff ℝ 2 F) (hInv : AreaInvariant F) :
    ∀ A ν, matVec A ν = 0 → matVec (gradient F A-A) ν = 0 := by
  intro A ν hν
  have hD : HasFDerivAt F (innerSL ℝ (gradient F A)) A :=
    ((hF.differentiable (by norm_num)) A).hasGradientAt.hasFDerivAt
  exact (matVec_zero_iff _ _).mpr
    (right_reflection_excess_zero hInv A (gradient F A) hD
      (fun j => ν j) ((matVec_zero_iff A ν).mp hν))

/-- Concrete density-level form of the perturbative Neumann argument. The
bounded right-hand side is the measurable fidelity gradient and the weak
equation is the one from the unconstrained variational problem. The original
small-value bound is inherited pointwise on the closed ball. -/
theorem neumann_picard_density {n k : ℕ} {p : ℝ≥0∞} {C : ℝ}
    (I : NeumannInputs n k p C) (hC : 0 ≤ C)
    (c : DomainPoint n) (R : ℝ) (hR : 0 < R)
    (u : SobolevField n k) (hu : W1 c R 2 u)
    (h : DomainPoint n → TargetPoint k) (hh : AEStronglyMeasurable h (ballMeasure c R))
    (hmean : (∫ x, h x ∂ballMeasure c R) = 0)
    (hpoint : ∀ᵐ x ∂ballMeasure c R, ‖h x‖ ≤ 1)
    (F : AreaMat n k → ℝ) (η : ℝ≥0) (hFc : ContDiff ℝ 2 F)
    (hInv : AreaInvariant F) (hBl : LipschitzWith η (fun A => gradient F A-A))
    (hη : (η:ℝ) < 1) (hCe : C * ((n:ℝ)*η) ≤ 1/2)
    (hWeak : WeakEuler c R (gradient F) u h)
    (σ : ℝ) (hclip : ∀ᵐ x ∂ballMeasure c R, ‖u.value x‖ ≤ σ) :
    ∃ (v : SobolevField n k) (H : DomainPoint n → HessMat n k),
      NeumannState c R p v H ∧ v.value =ᵐ[ballMeasure c R] u.value ∧
      v.grad =ᵐ[ballMeasure c R] u.grad ∧
      normP c R p H ≤ 2*C*normP c R p h ∧ WeakEuler c R (gradient F) v h ∧
      (∀ᵐ x ∂ballMeasure c R, ‖tensorTrace (H x)‖ ≤ 1 + ((n:ℝ)*η)*‖H x‖) ∧
      (∀ x ∈ Metric.closedBall c R, ‖v.value x‖ ≤ σ) := by
  let B := fun A => gradient F A-A
  have hLp : MemLp h p (ballMeasure c R) := MemLp.of_bound hh 1 hpoint
  have hW : GreenIdentity c R (u.grad+B ∘ u.grad) h := by
    intro φ hφ
    simpa [B] using hWeak φ hφ
  obtain ⟨v,H,hv,hval,hgrad,hbound,hWV,hStrong⟩ :=
    neumann_picardW2 I hC c R hR u hu h hLp hmean hpoint B η
      (gradient_excess_contDiff hFc) hBl hη hCe (gradient_excess_normal_zero hFc hInv) hW
  have hWeakV : WeakEuler c R (gradient F) v h := by
    intro φ hφ
    simpa [B] using hWV φ hφ
  exact ⟨v,H,hv,hval,hgrad,hbound,hWeakV,hStrong,
    neumannState_bound_of_ae_eq hR hv hval hclip⟩

end DeGiorgiCartesian
