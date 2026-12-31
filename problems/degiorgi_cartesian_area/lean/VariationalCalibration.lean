module

public import problems.degiorgi_cartesian_area.lean.VariationalCompetitor
public import problems.degiorgi_cartesian_area.lean.VariationalFidelity

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-- Ordinary density of smooth functions (hence W¹,² functions) in W¹,¹
on a ball, stated for actual first derivative representatives. -/
def SobolevDensityInput (n k : ℕ) : Prop :=
  ∀ c R (u : SobolevField n k), 0 < R → W1 c R 1 u →
    ∀ δ : ℝ, 0 < δ → ∃ φ : SobolevField n k, W1 c R 2 φ ∧
      (∫ x, ‖φ.value x - u.value x‖ ∂ballMeasure c R) < δ ∧
      (∫ x, ‖φ.grad x - u.grad x‖ ∂ballMeasure c R) < δ

/-- Weak Euler functional on a genuine W¹,¹ field when both coefficients are bounded. -/
noncomputable def eulerPairing {n k : ℕ} (c : DomainPoint n) (R : ℝ)
    (a : DomainPoint n → AreaMat n k) (h : DomainPoint n → TargetPoint k)
    (φ : SobolevField n k) : ℝ :=
  ∫ x, ⟪a x, φ.grad x⟫_ℝ + ⟪h x, φ.value x⟫_ℝ ∂ballMeasure c R

theorem bounded_inner_integrable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : α → E} {C : ℝ} (ha : AEStronglyMeasurable a μ)
    (hb : Integrable b μ) (haB : ∀ᵐ x ∂μ, ‖a x‖ ≤ C) :
    Integrable (fun x => ⟪a x, b x⟫_ℝ) μ := by
  refine (hb.norm.const_mul C).mono' ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable (ha.prodMk hb.1)) ?_
  filter_upwards [haB] with x hx
  exact (abs_real_inner_le_norm (a x) (b x)).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

theorem eulerPairing_integrable {n k : ℕ} {c : DomainPoint n} {R C D : ℝ}
    {a : DomainPoint n → AreaMat n k} {h : DomainPoint n → TargetPoint k}
    (ha : AEStronglyMeasurable a (ballMeasure c R))
    (hh : AEStronglyMeasurable h (ballMeasure c R))
    (hab : ∀ᵐ x ∂ballMeasure c R, ‖a x‖ ≤ C)
    (hhb : ∀ᵐ x ∂ballMeasure c R, ‖h x‖ ≤ D)
    {φ : SobolevField n k} {p : ℝ≥0∞} (hp : 1 ≤ p) (hφ : W1 c R p φ) :
    Integrable (fun x => ⟪a x, φ.grad x⟫_ℝ + ⟪h x, φ.value x⟫_ℝ) (ballMeasure c R) :=
  (bounded_inner_integrable ha (hφ.2.1.integrable hp) hab).add
    (bounded_inner_integrable hh (hφ.1.integrable hp) hhb)

/-- Quantitative continuity of the Euler pairing in the W¹,¹ norm. -/
theorem eulerPairing_diff_bound {n k : ℕ} {c : DomainPoint n} {R C D : ℝ}
    {a : DomainPoint n → AreaMat n k} {h : DomainPoint n → TargetPoint k}
    (ha : AEStronglyMeasurable a (ballMeasure c R))
    (hh : AEStronglyMeasurable h (ballMeasure c R))
    (hab : ∀ᵐ x ∂ballMeasure c R, ‖a x‖ ≤ C)
    (hhb : ∀ᵐ x ∂ballMeasure c R, ‖h x‖ ≤ D)
    {u φ : SobolevField n k} (hu : W1 c R 1 u) (hφ : W1 c R 2 φ) :
    ‖eulerPairing c R a h φ - eulerPairing c R a h u‖ ≤
      C * (∫ x, ‖φ.grad x - u.grad x‖ ∂ballMeasure c R) +
      D * (∫ x, ‖φ.value x - u.value x‖ ∂ballMeasure c R) := by
  have Iφ := eulerPairing_integrable ha hh hab hhb (by norm_num) hφ
  have Iu := eulerPairing_integrable ha hh hab hhb le_rfl hu
  have Ig := ((hφ.2.1.integrable (by norm_num)).sub (hu.2.1.integrable le_rfl)).norm.const_mul C
  change Integrable (fun x => C * ‖φ.grad x - u.grad x‖) (ballMeasure c R) at Ig
  have Iv := ((hφ.1.integrable (by norm_num)).sub (hu.1.integrable le_rfl)).norm.const_mul D
  change Integrable (fun x => D * ‖φ.value x - u.value x‖) (ballMeasure c R) at Iv
  unfold eulerPairing
  rw [← integral_sub Iφ Iu]
  calc
    _ ≤ ∫ x, C * ‖φ.grad x - u.grad x‖ + D * ‖φ.value x - u.value x‖ ∂ballMeasure c R := by
      apply norm_integral_le_of_norm_le (Ig.add Iv)
      filter_upwards [hab, hhb] with x hax hhx
      have he : ⟪a x, φ.grad x⟫_ℝ + ⟪h x, φ.value x⟫_ℝ -
          (⟪a x, u.grad x⟫_ℝ + ⟪h x, u.value x⟫_ℝ) =
          ⟪a x, φ.grad x - u.grad x⟫_ℝ + ⟪h x, φ.value x - u.value x⟫_ℝ := by
        rw [inner_sub_right, inner_sub_right]; ring
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hax (norm_nonneg _)))
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hhx (norm_nonneg _))))
    _ = _ := by rw [integral_add Ig Iv, integral_const_mul, integral_const_mul]

/-- The extension from W¹,² tests to all W¹,¹ tests follows from density, not
from a presumed calibration or an integration-by-parts identity for competitors. -/
theorem weakEuler_W11 {n k : ℕ} (hDensity : SobolevDensityInput n k)
    {c : DomainPoint n} {R C D : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {a : DomainPoint n → AreaMat n k} {h : DomainPoint n → TargetPoint k}
    (ha : AEStronglyMeasurable a (ballMeasure c R))
    (hh : AEStronglyMeasurable h (ballMeasure c R))
    (hab : ∀ᵐ x ∂ballMeasure c R, ‖a x‖ ≤ C)
    (hhb : ∀ᵐ x ∂ballMeasure c R, ‖h x‖ ≤ D)
    (hEuler : ∀ φ : SobolevField n k, W1 c R 2 φ → eulerPairing c R a h φ = 0)
    (u : SobolevField n k) (hu : W1 c R 1 u) :
    eulerPairing c R a h u = 0 := by
  by_contra hn
  let δ := ‖eulerPairing c R a h u‖ / (2 * (C + D + 1))
  have hd : 0 < δ := div_pos (norm_pos_iff.mpr hn) (by linarith)
  obtain ⟨φ,hφ,hv,hg⟩ := hDensity c R u hR hu δ hd
  have hb := eulerPairing_diff_bound ha hh hab hhb hu hφ
  rw [hEuler φ hφ, zero_sub, norm_neg] at hb
  have hlt : ‖eulerPairing c R a h u‖ ≤ C * δ + D * δ :=
    hb.trans (add_le_add (mul_le_mul_of_nonneg_left hg.le hC) (mul_le_mul_of_nonneg_left hv.le hD))
  have he : δ * (2 * (C + D + 1)) = ‖eulerPairing c R a h u‖ := by
    exact div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_nonneg hd.le hC, mul_nonneg hd.le hD]

end DeGiorgiCartesian
