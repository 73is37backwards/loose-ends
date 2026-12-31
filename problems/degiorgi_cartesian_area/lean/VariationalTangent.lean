module

public import problems.degiorgi_cartesian_area.lean.VariationalCalibration

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-- Original (unsmoothed) area-plus-fidelity density of Sobolev representatives. -/
noncomputable def originalDensity {n k : ℕ} (g : DomainPoint n → TargetPoint k)
    (u : SobolevField n k) (x : DomainPoint n) : ℝ :=
  cartesianArea (u.grad x) + ‖u.value x - g x‖

theorem originalDensity_nonneg {n k : ℕ} (g : DomainPoint n → TargetPoint k)
    (u : SobolevField n k) (x : DomainPoint n) : 0 ≤ originalDensity g u x :=
  add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

theorem originalDensity_measurable {n k : ℕ} {c : DomainPoint n} {R : ℝ}
    (hA : Continuous (@cartesianArea n k)) {g : DomainPoint n → TargetPoint k}
    (hg : AEStronglyMeasurable g (ballMeasure c R)) {u : SobolevField n k}
    (hu : W1 c R 1 u) : AEStronglyMeasurable (originalDensity g u) (ballMeasure c R) :=
  (hA.comp_aestronglyMeasurable hu.2.1.aestronglyMeasurable).add
    (hu.1.aestronglyMeasurable.sub hg).norm

theorem originalDensity_integrable_of_finite {n k : ℕ} {c : DomainPoint n} {R : ℝ}
    (hA : Continuous (@cartesianArea n k)) {g : DomainPoint n → TargetPoint k}
    (hg : AEStronglyMeasurable g (ballMeasure c R)) {u : SobolevField n k}
    (hu : W1 c R 1 u)
    (hfin : (∫⁻ x, ENNReal.ofReal (originalDensity g u x) ∂ballMeasure c R) < ⊤) :
    Integrable (originalDensity g u) (ballMeasure c R) :=
  ⟨originalDensity_measurable hA hg hu,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (originalDensity_nonneg g u))).2 hfin⟩

theorem originalDensity_integrable_of_bounded {n k : ℕ} {c : DomainPoint n} {R σ b : ℝ}
    (hA : Continuous (@cartesianArea n k)) {g : DomainPoint n → TargetPoint k}
    (hg : AEStronglyMeasurable g (ballMeasure c R)) {u : SobolevField n k}
    (hu : W1 c R 1 u) (hgb : ∀ᵐ x ∂ballMeasure c R, ‖g x‖ ≤ σ)
    (hub : ∀ᵐ x ∂ballMeasure c R, ‖u.value x‖ ≤ σ)
    (hgrad : ∀ᵐ x ∂ballMeasure c R, ‖u.grad x‖ ≤ b) :
    Integrable (originalDensity g u) (ballMeasure c R) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : AreaMat n k) b).exists_bound_of_continuousOn hA.continuousOn
  apply (integrable_const (C + 2*σ)).mono'
  · exact originalDensity_measurable hA hg hu
  · filter_upwards [hgb,hub,hgrad] with x hgx hux hdx
    rw [Real.norm_eq_abs, abs_of_nonneg (originalDensity_nonneg g u x)]
    have hP : u.grad x ∈ Metric.closedBall 0 b := by simpa [Metric.mem_closedBall, dist_zero_right] using hdx
    have ha := hC _ hP
    rw [Real.norm_eq_abs] at ha
    have hf := norm_sub_le (u.value x) (g x)
    unfold originalDensity
    linarith [le_abs_self (cartesianArea (u.grad x))]

/-- Global calibration at a small-gradient regularized solution. Only the original
density and actual L¹ integrals appear in the conclusion; no assumption of global
convexity of Cartesian area is made. -/
theorem calibrated_original_compare {n k : ℕ} (hDensity : SobolevDensityInput n k)
    {c : DomainPoint n} {R ε C b : ℝ} (hR : 0 < R) (hε : 0 < ε) (hC : 0 ≤ C)
    (DF : AreaMat n k → AreaMat n k) (hDF : Continuous DF)
    (hSupport : ∀ P : AreaMat n k, ‖P‖ ≤ b → ∀ Q : AreaMat n k,
      cartesianArea P + ⟪DF P, Q - P⟫_ℝ ≤ cartesianArea Q)
    {g : DomainPoint n → TargetPoint k} {u v : SobolevField n k}
    (hu : W1 c R 1 u) (hv : W1 c R 1 v)
    (hgrad : ∀ᵐ x ∂ballMeasure c R, ‖u.grad x‖ ≤ b)
    (hflux : ∀ᵐ x ∂ballMeasure c R, ‖DF (u.grad x)‖ ≤ C)
    (hhmeas : AEStronglyMeasurable (fun x => fidelityGradient ε (u.value x) (g x)) (ballMeasure c R))
    (hEuler : WeakEuler c R DF u (fun x => fidelityGradient ε (u.value x) (g x)))
    (Iu : Integrable (originalDensity g u) (ballMeasure c R))
    (Iv : Integrable (originalDensity g v) (ballMeasure c R)) :
    (∫⁻ x, ENNReal.ofReal (originalDensity g u x) ∂ballMeasure c R) ≤
      (∫⁻ x, ENNReal.ofReal (originalDensity g v x) ∂ballMeasure c R) +
        ENNReal.ofReal ε * ballMeasure c R Set.univ := by
  let a := fun x => DF (u.grad x)
  let h := fun x => fidelityGradient ε (u.value x) (g x)
  have hameas : AEStronglyMeasurable a (ballMeasure c R) :=
    hDF.comp_aestronglyMeasurable hu.2.1.aestronglyMeasurable
  have hhB : ∀ᵐ x ∂ballMeasure c R, ‖h x‖ ≤ 1 :=
    Filter.Eventually.of_forall fun x => fidelityGradient_norm_le hε _ _
  have hw := hv.sub le_rfl hu
  have hE := weakEuler_W11 hDensity hR hC zero_le_one hameas hhmeas hflux hhB hEuler (v.sub u) hw
  have Iw := eulerPairing_integrable hameas hhmeas hflux hhB le_rfl hw
  have hpoint : ∀ᵐ x ∂ballMeasure c R,
      originalDensity g u x + (⟪a x, (v.sub u).grad x⟫_ℝ + ⟪h x, (v.sub u).value x⟫_ℝ) ≤
        originalDensity g v x + ε := by
    filter_upwards [hgrad] with x hx
    have ht := hSupport (u.grad x) hx (v.grad x)
    have hf := smoothFidelity_tangent hε (u.value x) (g x) (v.value x)
    have hl := norm_le_smoothFidelity ε (u.value x) (g x)
    have hr := smoothFidelity_le_norm_add hε.le (v.value x) (g x)
    simp only [SobolevField.sub_grad, SobolevField.sub_value, originalDensity, a, h]
    linarith
  have hi := integral_mono_ae (Iu.add Iw) (Iv.add (integrable_const ε)) hpoint
  rw [integral_add' Iu Iw, integral_add' Iv (integrable_const ε)] at hi
  change (∫ x, originalDensity g u x ∂ballMeasure c R) + eulerPairing c R a h (v.sub u) ≤ _ at hi
  rw [hE, add_zero, integral_const, smul_eq_mul] at hi
  rw [← ofReal_integral_eq_lintegral_ofReal Iu (Filter.Eventually.of_forall (originalDensity_nonneg g u)),
    ← ofReal_integral_eq_lintegral_ofReal Iv (Filter.Eventually.of_forall (originalDensity_nonneg g v))]
  apply (ENNReal.ofReal_le_ofReal hi).trans_eq
  rw [ENNReal.ofReal_add (integral_nonneg (originalDensity_nonneg g v)) (by positivity)]
  congr 1
  rw [MeasureTheory.measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]

end DeGiorgiCartesian
