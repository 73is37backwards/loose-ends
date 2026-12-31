module

public import problems.degiorgi_cartesian_area.lean.NeumannPicardRegular

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace

theorem GreenIdentity.congr_flux {n k : ℕ} {c : DomainPoint n} {R : ℝ}
    {P Q : DomainPoint n → AreaMat n k} {f : DomainPoint n → TargetPoint k}
    (h : GreenIdentity c R P f) (heq : P =ᵐ[ballMeasure c R] Q) :
    GreenIdentity c R Q f := by
  intro φ hφ
  rw [← h φ hφ]
  apply integral_congr_ae
  filter_upwards [heq] with x hx
  rw [hx]

/-- Distributional uniqueness turns the actual weak equation and the two
Gauss--Green identities into the a.e. strong equation. -/
theorem neumann_strong_equation {n k : ℕ} {p : ℝ≥0∞} {C : ℝ}
    (I : NeumannInputs n k p C) (c : DomainPoint n) (R : ℝ) (hR : 0 < R)
    (v : SobolevField n k) (H : DomainPoint n → HessMat n k)
    (hv : NeumannState c R p v H)
    (h : DomainPoint n → TargetPoint k) (hh : MemLp h p (ballMeasure c R))
    (B : AreaMat n k → AreaMat n k) (η : ℝ≥0) (hBc : ContDiff ℝ 1 B)
    (hBl : LipschitzWith η B)
    (hBn : ∀ A ν, matVec A ν = 0 → matVec (B A) ν = 0)
    (hWeak : GreenIdentity c R (v.grad + B ∘ v.grad) h) :
    ∀ᵐ x ∂ballMeasure c R,
      tensorTrace (H x) = h x - tensorTrace (chainTensor B (v.grad x) (H x)) := by
  have hBd : ∀ A, ‖fderiv ℝ B A‖ ≤ (η:ℝ) :=
    fun A => norm_fderiv_le_of_lipschitz ℝ hBl
  let P := B ∘ v.grad
  let D := fun x => chainTensor B (v.grad x) (H x)
  let d := fun x => tensorTrace (D x)
  let L := fun x => tensorTrace (H x)
  obtain ⟨hP,hD,hweak⟩ := I.chain c R hR v H hv.1 B η hBc hBd
  have hPc : ContinuousOn P (Metric.closedBall c R) :=
    hBc.continuous.comp_continuousOn hv.2.2.2.1
  have hPn : normalZero c R P := hv.2.2.2.2.2.comp hBn
  obtain ⟨_,hgP⟩ := I.green c R hR P D hP hD hweak hPc hPn
  obtain ⟨_,hgL⟩ := I.green c R hR v.grad H
    hv.1.1.2.1 hv.1.2.1 hv.1.2.2 hv.2.2.2.1 hv.2.2.2.2.2
  have hd := (memLp_tensorTrace hD).mono_exponent I.exponent
  have hL := (memLp_tensorTrace hv.1.2.1).mono_exponent I.exponent
  have hh2 := hh.mono_exponent I.exponent
  have hP2 := hP.mono_exponent I.exponent
  have hsum : MemLp (L+d) 2 (ballMeasure c R) := hL.add hd
  have hf_eq : L =ᵐ[ballMeasure c R] L+d-d := ae_of_all _ (fun x => by simp)
  have hgSum := picard_weak_equation hv.2.1.2.1 hP2 hsum hd hf_eq hgL hgP
  have hu : (L+d) =ᵐ[ballMeasure c R] h := by
    apply I.distribution_unique c R hR (L+d) h hsum hh2
    intro φ hφ
    have e1 := hgSum φ hφ
    have e2 := hWeak φ hφ
    have hG := integrable_inner_memLp (hv.2.1.2.1.add hP2) hφ.2.1
    have hF := integrable_inner_memLp hsum hφ.1
    have hH := integrable_inner_memLp hh2 hφ.1
    have eq1 := integral_add hG hF
    have eq2 := integral_add hG hH
    simp only [Pi.add_apply] at eq1 eq2 e1 e2
    rw [eq1] at e1
    rw [eq2] at e2
    simp only [Pi.add_apply]
    linarith
  filter_upwards [hu] with x hx
  change L x + d x = h x at hx
  exact eq_sub_of_add_eq hx

/-- The actual nonlinear-to-linear perturbation argument, with the original
weak solution identified a.e. with a regular representative and the strong
pointwise (a.e.) Laplacian bound needed for the small-gradient estimate. -/
theorem neumann_picardW2 {n k : ℕ} {p : ℝ≥0∞} {C : ℝ}
    (I : NeumannInputs n k p C) (hC : 0 ≤ C)
    (c : DomainPoint n) (R : ℝ) (hR : 0 < R)
    (u : SobolevField n k) (hu : W1 c R 2 u)
    (h : DomainPoint n → TargetPoint k) (hh : MemLp h p (ballMeasure c R))
    (hmean : (∫ x, h x ∂ballMeasure c R) = 0)
    (hpoint : ∀ᵐ x ∂ballMeasure c R, ‖h x‖ ≤ 1)
    (B : AreaMat n k → AreaMat n k) (η : ℝ≥0) (hBc : ContDiff ℝ 1 B)
    (hBl : LipschitzWith η B) (hη : (η:ℝ) < 1)
    (hCe : C * ((n:ℝ)*η) ≤ 1/2)
    (hBn : ∀ A ν, matVec A ν = 0 → matVec (B A) ν = 0)
    (hWeak : GreenIdentity c R (u.grad + B ∘ u.grad) h) :
    ∃ (v : SobolevField n k) (H : DomainPoint n → HessMat n k),
      NeumannState c R p v H ∧ v.value =ᵐ[ballMeasure c R] u.value ∧
      v.grad =ᵐ[ballMeasure c R] u.grad ∧
      normP c R p H ≤ 2*C*normP c R p h ∧
      GreenIdentity c R (v.grad + B ∘ v.grad) h ∧
      (∀ᵐ x ∂ballMeasure c R, ‖tensorTrace (H x)‖ ≤ 1 + ((n:ℝ)*η)*‖H x‖) := by
  obtain ⟨v,H,hv,hval,hgrad,hbound⟩ :=
    neumann_picard_regular I hC c R hR u hu h hh hmean B η hBc hBl hη hCe hBn hWeak
  have hflux : u.grad+B ∘ u.grad =ᵐ[ballMeasure c R] v.grad+B ∘ v.grad := by
    filter_upwards [hgrad] with x hx
    simp [hx]
  have hWeakv := hWeak.congr_flux hflux
  have hS := neumann_strong_equation I c R hR v H hv h hh B η hBc hBl hBn hWeakv
  have hBd : ∀ A, ‖fderiv ℝ B A‖ ≤ (η:ℝ) :=
    fun A => norm_fderiv_le_of_lipschitz ℝ hBl
  refine ⟨v,H,hv,hval,hgrad,hbound,hWeakv,?_⟩
  filter_upwards [hS,hpoint] with x hx hhx
  rw [hx]
  exact (norm_sub_le _ _).trans
    (add_le_add hhx (norm_trace_chain_le η.coe_nonneg hBd _ _))

end DeGiorgiCartesian
