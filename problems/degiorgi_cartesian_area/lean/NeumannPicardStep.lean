module

public import problems.degiorgi_cartesian_area.lean.NeumannPicardTrace

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace BigOperators

theorem GreenIdentity.congr_div {n k : ℕ} {c : DomainPoint n} {R : ℝ}
    {P : DomainPoint n → AreaMat n k} {f g : DomainPoint n → TargetPoint k}
    (h : GreenIdentity c R P f) (heq : f =ᵐ[ballMeasure c R] g) :
    GreenIdentity c R P g := by
  intro φ hφ
  rw [← h φ hφ]
  apply integral_congr_ae
  filter_upwards [heq] with x hx
  rw [hx]

/-- Reflection invariance is used only through the genuinely pointwise
normal-flux implication. It preserves the zero boundary trace of the excess. -/
theorem normalZero.comp {n k : ℕ} {c : DomainPoint n} {R : ℝ}
    {P : DomainPoint n → AreaMat n k} {B : AreaMat n k → AreaMat n k}
    (hP : normalZero c R P)
    (hB : ∀ A ν, matVec A ν = 0 → matVec (B A) ν = 0) :
    normalZero c R (B ∘ P) :=
  fun x hx => hB (P x) (x-c) (hP x hx)

/-- One step of the nonlinear iteration is constructed from the classical
linear Poisson inverse. Compatibility of its right-hand side is derived from
the actual continuous boundary trace, not assumed for the iteration. -/
theorem neumann_picard_step {n k : ℕ} {p : ℝ≥0∞} {C : ℝ}
    (I : NeumannInputs n k p C) (hC : 0 ≤ C)
    (c : DomainPoint n) (R : ℝ) (hR : 0 < R)
    (h : DomainPoint n → TargetPoint k) (hh : MemLp h p (ballMeasure c R))
    (hmean : (∫ x, h x ∂ballMeasure c R) = 0)
    (B : AreaMat n k → AreaMat n k) (η : ℝ≥0) (hBc : ContDiff ℝ 1 B)
    (hBl : LipschitzWith η B)
    (hBn : ∀ A ν, matVec A ν = 0 → matVec (B A) ν = 0)
    (v : SobolevField n k) (H : DomainPoint n → HessMat n k)
    (hv : NeumannState c R p v H) :
    ∃ (v' : SobolevField n k) (H' : DomainPoint n → HessMat n k),
      NeumannState c R p v' H' ∧ (∫ x, v'.value x ∂ballMeasure c R) = 0 ∧
      GreenIdentity c R (v'.grad + B ∘ v.grad) h ∧
      normP c R p H' ≤ C * (normP c R p h + ((n:ℝ) * η) * normP c R p H) := by
  have hBd : ∀ A, ‖fderiv ℝ B A‖ ≤ (η:ℝ) :=
    fun A => norm_fderiv_le_of_lipschitz ℝ hBl
  let P := B ∘ v.grad
  let D := fun x => chainTensor B (v.grad x) (H x)
  let d := fun x => tensorTrace (D x)
  obtain ⟨hP,hD,hweak⟩ := I.chain c R hR v H hv.1 B η hBc hBd
  have hPc : ContinuousOn P (Metric.closedBall c R) :=
    hBc.continuous.comp_continuousOn hv.2.2.2.1
  have hPn : normalZero c R P := hv.2.2.2.2.2.comp hBn
  obtain ⟨hdmean, hgreenP⟩ := I.green c R hR P D hP hD hweak hPc hPn
  have hd : MemLp d p (ballMeasure c R) := memLp_tensorTrace hD
  have hf : MemLp (h-d) p (ballMeasure c R) := hh.sub hd
  have hfmean : (∫ x, (h-d) x ∂ballMeasure c R) = 0 := by
    have e := integral_sub (hh.integrable (le_trans (by norm_num) I.exponent))
      (hd.integrable (le_trans (by norm_num) I.exponent))
    rw [hmean, hdmean, sub_zero] at e
    exact e
  obtain ⟨v', H', hv', hv'mean, H'eq, H'bound⟩ :=
    I.poisson c R hR (h-d) hf hfmean
  obtain ⟨_,hg'⟩ := I.green c R hR v'.grad H'
    hv'.1.1.2.1 hv'.1.2.1 hv'.1.2.2 hv'.2.2.2.1 hv'.2.2.2.2.2
  have hh2 := hh.mono_exponent I.exponent
  have hd2 := hd.mono_exponent I.exponent
  have hP2 := hP.mono_exponent I.exponent
  have hG := picard_weak_equation hv'.2.1.2.1 hP2 hh2 hd2
    (EventuallyEq.rfl) (hg'.congr_div H'eq) hgreenP
  have hd_bound : normP c R p d ≤ ((n:ℝ)*η) * normP c R p H :=
    lpNorm_le_mul (mul_nonneg (Nat.cast_nonneg _) η.coe_nonneg) hd.aestronglyMeasurable
      hv.1.2.1 (ae_of_all _ (fun x => norm_trace_chain_le η.coe_nonneg hBd _ _))
  have hfbound := lpNorm_sub_le (le_trans (by norm_num) I.exponent) hh hd
  have hfb : normP c R p (h-d) ≤ normP c R p h + ((n:ℝ)*η)*normP c R p H :=
    (show normP c R p (h-d) ≤ normP c R p h + normP c R p d from hfbound).trans
      (by linarith)
  exact ⟨v', H', hv', hv'mean, hG, H'bound.trans (mul_le_mul_of_nonneg_left hfb hC)⟩

end DeGiorgiCartesian
