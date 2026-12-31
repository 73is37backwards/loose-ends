module

public import problems.degiorgi_cartesian_area.lean.AreaSupportMatrix
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace DeGiorgiCartesian

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A differentiable convex function has its usual supporting plane on a convex set. -/
theorem convexOn_tangent {H : E → ℝ} {S : Set E} (hC : ConvexOn ℝ S H)
    {P Q : E} (hp : P ∈ S) (hq : Q ∈ S) {L : E →L[ℝ] ℝ}
    (hD : HasFDerivAt H L P) : H P + L (Q-P) ≤ H Q := by
  let g := AffineMap.lineMap (k := ℝ) P Q
  have hC' : ConvexOn ℝ (g ⁻¹' S) (H ∘ g) := hC.comp_affineMap g
  have h0 : (0 : ℝ) ∈ g ⁻¹' S := by simpa [g] using hp
  have h1 : (1 : ℝ) ∈ g ⁻¹' S := by simpa [g] using hq
  have hg : HasDerivAt (fun t : ℝ => g t) (Q-P) 0 := by
    have ht := ((hasDerivAt_id (0 : ℝ)).smul_const (Q-P)).add_const P
    simpa [g, AffineMap.lineMap_apply] using ht
  have hd : HasDerivAt (H ∘ g) (L (Q-P)) 0 := by
    apply hD.comp_hasDerivAt_of_eq 0 hg
    simp [g]
  have hs := hC'.le_slope_of_hasDerivAt h0 h1 zero_lt_one hd
  simp [slope, g] at hs
  rw [map_sub]
  linarith

/-- For inputs outside the ball of radius `d`, a single positive linear bound for `√(1+r²)`. -/
theorem sqrt_ge_one_add_linear {d r : ℝ} (hd : 0 < d) (hr : d ≤ r) :
    1 + min (d/4) (1/2) * r ≤ Real.sqrt (1 + r^2) := by
  let c := min (d/4) (1/2)
  have hc : 0 ≤ c := le_min (by linarith) (by norm_num)
  have hc1 : c ≤ 1/2 := min_le_right _ _
  have hc2 : c ≤ d/4 := min_le_left _ _
  have hr0 : 0 ≤ r := by linarith
  have hmul := mul_nonneg hc hr0
  have hc3 : c^2 ≤ 1/4 := by nlinarith
  have h4 : 2*c ≤ (1-c^2)*r := by
    calc 2*c ≤ d/2 := by linarith
         _ ≤ r/2 := by linarith
         _ ≤ (1-c^2)*r := by nlinarith [mul_nonneg (show 0 ≤ 1/2-c^2 by linarith) hr0]
  have h5 := mul_le_mul_of_nonneg_right h4 hr0
  apply (Real.le_sqrt (by linarith : 0 ≤ 1 + c*r) (by positivity)).2
  nlinarith

/-- Local convexity and the area lower bound imply a *global* supporting plane at
all sufficiently small matrices; global convexity of the density is not required. -/
theorem global_support_of_small_deriv {H : E → ℝ} {d b : ℝ} (hd : 0 < d) (hb : b ≤ d)
    (h0 : H 0 = 1) (hLower : ∀ Q, Real.sqrt (1+‖Q‖^2) ≤ H Q)
    (hC : ConvexOn ℝ (Metric.closedBall 0 d) H)
    (hD : ∀ P, ‖P‖ ≤ b → DifferentiableAt ℝ H P)
    (hSmall : ∀ P, ‖P‖ ≤ b → ‖fderiv ℝ H P‖ ≤ min (d/4) (1/2)) :
    ∀ P, ‖P‖ ≤ b → ∀ Q, H P + (fderiv ℝ H P) (Q-P) ≤ H Q := by
  intro P hp Q
  have hpc : P ∈ Metric.closedBall 0 d := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hp.trans hb
  have hdP := (hD P hp).hasFDerivAt
  by_cases hq : ‖Q‖ ≤ d
  · apply convexOn_tangent hC hpc _ hdP
    simpa [Metric.mem_closedBall, dist_zero_right] using hq
  · have hqc : d ≤ ‖Q‖ := le_of_lt (lt_of_not_ge hq)
    have hzero : (0 : E) ∈ Metric.closedBall 0 d := by simpa using hd.le
    have ht0 := convexOn_tangent hC hpc hzero hdP
    rw [h0, zero_sub, map_neg] at ht0
    have hnorm := (fderiv ℝ H P).le_opNorm Q
    have hbound : (fderiv ℝ H P) Q ≤ min (d/4) (1/2) * ‖Q‖ := by
      calc (fderiv ℝ H P) Q ≤ ‖(fderiv ℝ H P) Q‖ := by simp [Real.norm_eq_abs, le_abs_self]
        _ ≤ ‖fderiv ℝ H P‖ * ‖Q‖ := hnorm
        _ ≤ _ := mul_le_mul_of_nonneg_right (hSmall P hp) (norm_nonneg Q)
    have hl := (sqrt_ge_one_add_linear hd hqc).trans (hLower Q)
    rw [map_sub]
    linarith

/-- Existence of a positive global-support radius follows just from local convexity
and continuity of the derivative at the zero-gradient point. -/
theorem global_support_radius {H : E → ℝ} {d : ℝ} (hd : 0 < d)
    (h0 : H 0 = 1) (hLower : ∀ Q, Real.sqrt (1+‖Q‖^2) ≤ H Q)
    (hC : ConvexOn ℝ (Metric.closedBall 0 d) H)
    (hD : Differentiable ℝ H) (hCont : ContinuousAt (fderiv ℝ H) 0)
    (hDer0 : fderiv ℝ H 0 = 0) :
    ∃ b > 0, b ≤ d ∧ ∀ P, ‖P‖ ≤ b → ∀ Q,
      H P + (fderiv ℝ H P) (Q-P) ≤ H Q := by
  have hc : 0 < min (d/4) (1/2) := lt_min (by linarith) (by norm_num)
  obtain ⟨ε,hε,hE⟩ := Metric.continuousAt_iff.mp hCont _ hc
  let b := min (ε/2) d
  have hb : 0 < b := lt_min (by linarith) hd
  have hbd : b ≤ d := min_le_right _ _
  refine ⟨b,hb,hbd,global_support_of_small_deriv hd hbd h0 hLower hC (fun P _ => hD P) ?_⟩
  intro P hP
  have hεp : dist P 0 < ε := by
    rw [dist_zero_right]
    have hP' : ‖P‖ ≤ ε/2 := hP.trans (min_le_left _ _)
    linarith
  have h := hE hεp
  rw [hDer0, dist_zero_right] at h
  exact h.le

end DeGiorgiCartesian
