module

public import problems.komornik_loreti_bernstein.lean.Gram
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Integration by parts for truncated powers of the cosine
-/

@[expose] public section

namespace KomornikLoreti

open Set Real Filter MeasureTheory
open scoped Topology

/-- The derivative of `cosPow M`, extended by zero to the end points of the support. -/
noncomputable def dcosPow (M : ℕ) (t : ℝ) : ℝ :=
  if |t| < π / 2 then -(M * cos t ^ (M - 1) * sin t) else 0

lemma cosPow_of_lt {M : ℕ} {t : ℝ} (h : |t| < π / 2) : cosPow M t = cos t ^ M := ite_eq_left h

lemma cosPow_of_not_lt {M : ℕ} {t : ℝ} (h : ¬ |t| < π / 2) : cosPow M t = 0 := ite_eq_right h

lemma dcosPow_of_lt {M : ℕ} {t : ℝ} (h : |t| < π / 2) :
    dcosPow M t = -(M * cos t ^ (M - 1) * sin t) := ite_eq_left h

lemma dcosPow_of_not_lt {M : ℕ} {t : ℝ} (h : ¬ |t| < π / 2) : dcosPow M t = 0 := ite_eq_right h

lemma hasDerivAt_cosPow_of_ne {M : ℕ} {t : ℝ} (ht : |t| ≠ π / 2) :
    HasDerivAt (cosPow M) (dcosPow M t) t := by
  rcases ht.lt_or_gt with h | h
  · rw [dcosPow_of_lt h]
    refine (((hasDerivAt_cos t).pow M).congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const h] with y hy
    simp [cosPow_of_lt hy]
  · rw [dcosPow_of_not_lt h.not_gt]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt continuous_abs.continuousAt h] with y hy
    rw [cosPow_of_not_lt hy.not_gt]

lemma abs_cos_le_of_abs_eq {t y : ℝ} (ht : |t| = π / 2) : |cos y| ≤ |y - t| := by
  have h0 : cos t = 0 := by rw [← cos_abs, ht, cos_pi_div_two]
  have h1 : |sin t| = 1 := by
    have := sin_sq_add_cos_sq t
    rw [h0] at this
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
    linarith
  have h2 : cos y = -(sin (y - t) * sin t) := by
    conv_lhs => rw [show y = (y - t) + t by ring, cos_add, h0]
    ring
  rw [h2, abs_neg, abs_mul, h1, mul_one]
  exact abs_sin_le_abs

lemma hasDerivAt_cosPow {M : ℕ} (hM : 2 ≤ M) (t : ℝ) : HasDerivAt (cosPow M) (dcosPow M t) t := by
  by_cases ht : |t| = π / 2
  swap
  · exact hasDerivAt_cosPow_of_ne ht
  rw [dcosPow_of_not_lt ht.not_lt]
  have h : cosPow M =O[𝓝 t] fun y => ‖y - t‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)
    rw [one_mul, norm_pow, norm_norm, norm_eq_abs, norm_eq_abs]
    by_cases hy : |y| < π / 2
    · rw [cosPow_of_lt hy, abs_pow]
      exact (pow_le_pow_of_le_one (abs_nonneg _) (abs_cos_le_one _) hM).trans
        (pow_le_pow_left₀ (abs_nonneg _) (abs_cos_le_of_abs_eq ht) 2)
    · rw [cosPow_of_not_lt hy, abs_zero]
      positivity
  simpa using (h.hasFDerivAt one_lt_two).hasDerivAt

lemma measurable_cosPow (M : ℕ) : Measurable (cosPow M) :=
  Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
    (by fun_prop) measurable_const

lemma measurable_dcosPow (M : ℕ) : Measurable (dcosPow M) :=
  Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
    (by fun_prop) measurable_const

lemma abs_cosPow_le (M : ℕ) (t : ℝ) : |cosPow M t| ≤ 1 := by
  by_cases h : |t| < π / 2
  · rw [cosPow_of_lt h, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)
  · simp [cosPow_of_not_lt h]

lemma abs_dcosPow_le (M : ℕ) (t : ℝ) : |dcosPow M t| ≤ M := by
  by_cases h : |t| < π / 2
  · rw [dcosPow_of_lt h, abs_neg, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    have h1 := pow_le_one₀ (n := M - 1) (abs_nonneg _) (abs_cos_le_one t)
    calc (M : ℝ) * |cos t| ^ (M - 1) * |sin t| ≤ M * 1 * 1 := by
          gcongr
          exact abs_sin_le_one t
      _ = M := by ring
  · simp [dcosPow_of_not_lt h]

/-- A product of bounded measurable functions, the second supported in a window, is integrable. -/
lemma integrable_mul_window {f g : ℝ → ℝ} {A B v : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hA : ∀ t, |f t| ≤ A) (hB : ∀ t, |g t| ≤ B) (hg0 : ∀ t, ¬ |t| < π / 2 → g t = 0) (u : ℝ) :
    Integrable fun x => f (x - u) * g (x - v) := by
  have hA0 := (abs_nonneg _).trans (hA 0)
  refine Integrable.mono' (g := (Icc (v - π / 2) (v + π / 2)).indicator fun _ => A * B) ?_ ?_ ?_
  · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  · exact ((hf.comp (measurable_id.sub_const u)).mul
      (hg.comp (measurable_id.sub_const v))).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    by_cases h : |x - v| < π / 2
    · have h1 := abs_lt.1 h
      rw [indicator_of_mem (mem_Icc.2 ⟨by linarith, by linarith⟩), norm_mul]
      exact mul_le_mul (hA _) (hB _) (abs_nonneg _) hA0
    · rw [hg0 _ h, mul_zero, norm_zero]
      exact indicator_nonneg (fun _ _ => mul_nonneg hA0 ((abs_nonneg _).trans (hB 0))) _

lemma integral_window {F : ℝ → ℝ} {v : ℝ} (hF : ∀ x, ¬ |x - v| < π / 2 → F x = 0) :
    ∫ x, F x = ∫ x in (v - π / 2)..(v + π / 2), F x := by
  refine (intervalIntegral.integral_eq_integral_of_support_subset fun x hx => ?_).symm
  have h : |x - v| < π / 2 := by
    by_contra h
    exact hx (hF x h)
  have h1 := abs_lt.1 h
  exact ⟨by linarith, by linarith⟩

lemma integral_window_congr {F G : ℝ → ℝ} {v : ℝ} (hF : ∀ x, ¬ |x - v| < π / 2 → F x = 0)
    (hFG : ∀ x, |x - v| < π / 2 → F x = G x) :
    ∫ x, F x = ∫ x in (v - π / 2)..(v + π / 2), G x := by
  rw [integral_window hF, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    intervalIntegral.integral_of_le (by linarith [pi_pos]),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx =>
    hFG x (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)

/-- Lemma 4.1 of Komornik and Loreti, before summation. -/
lemma integral_dcosPow_mul {q : ℕ} (u v : ℝ) :
    ∫ x, dcosPow (q + 2) (x - u) * dcosPow (q + 2) (x - v) =
      ((q + 2 : ℕ) : ℝ) ^ 2 * (∫ x, cosPow (q + 2) (x - u) * cosPow (q + 2) (x - v)) -
        ((q + 2 : ℕ) : ℝ) * (q + 1) * ∫ x, cosPow (q + 2) (x - u) * cosPow q (x - v) := by
  set M : ℝ := ((q + 2 : ℕ) : ℝ) with hM
  have hMq : M = q + 2 := by rw [hM]; push_cast; ring
  set s : ℝ → ℝ := fun x => -(M * cos (x - v) ^ (q + 1) * sin (x - v)) with hs
  set s' : ℝ → ℝ := fun x => -(M ^ 2 * cos (x - v) ^ (q + 2)) + M * (q + 1) * cos (x - v) ^ q
    with hs'
  have hds : ∀ x, HasDerivAt s (s' x) x := fun x => by
    have h1 : HasDerivAt (fun x => cos (x - v)) (-sin (x - v)) x := by
      simpa using ((hasDerivAt_id x).sub_const v).cos
    have h2 : HasDerivAt (fun x => sin (x - v)) (cos (x - v)) x := by
      simpa using ((hasDerivAt_id x).sub_const v).sin
    refine (((h1.pow (q + 1)).const_mul M).mul h2).neg.congr_deriv ?_
    have := sin_sq_add_cos_sq (x - v)
    simp only [hs', hMq, Nat.add_sub_cancel, Pi.pow_apply]
    push_cast
    linear_combination ((q + 2) * (q + 1) * cos (x - v) ^ q : ℝ) * this
  have hdu : ∀ x, HasDerivAt (fun x => cosPow (q + 2) (x - u)) (dcosPow (q + 2) (x - u)) x :=
    fun x => (hasDerivAt_cosPow (by omega) (x - u)).comp_sub_const x u
  have hsc : Continuous s := by fun_prop
  have hsc' : Continuous s' := by fun_prop
  have hdi : IntervalIntegrable (fun x => dcosPow (q + 2) (x - u)) volume
      (v - π / 2) (v + π / 2) := by
    refine (intervalIntegrable_const (c := ((q + 2 : ℕ) : ℝ))).mono_fun
      ((measurable_dcosPow _).comp (measurable_id.sub_const u)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    change |dcosPow (q + 2) (x - u)| ≤ |((q + 2 : ℕ) : ℝ)|
    rw [Nat.abs_cast]
    exact abs_dcosPow_le _ _
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hdu x)
    (fun x _ => hds x) hdi (hsc'.intervalIntegrable (v - π / 2) (v + π / 2))
  have hb1 : s (v + π / 2) = 0 := by simp [hs]
  have hb2 : s (v - π / 2) = 0 := by
    simp only [hs, show v - π / 2 - v = -(π / 2) by ring, cos_neg, cos_pi_div_two]
    simp
  rw [hb1, hb2, mul_zero, mul_zero, sub_zero, zero_sub] at hparts
  have e1 : ∫ x, dcosPow (q + 2) (x - u) * dcosPow (q + 2) (x - v) =
      ∫ x in (v - π / 2)..(v + π / 2), dcosPow (q + 2) (x - u) * s x :=
    integral_window_congr (fun x hx => by rw [dcosPow_of_not_lt hx, mul_zero])
      fun x hx => by rw [dcosPow_of_lt (M := q + 2) (t := x - v) hx]; rfl
  have hi1 := integrable_mul_window (v := v) (measurable_cosPow (q + 2)) (measurable_cosPow (q + 2))
    (abs_cosPow_le _) (abs_cosPow_le _) (fun t ht => cosPow_of_not_lt ht) u
  have hi2 := integrable_mul_window (v := v) (measurable_cosPow (q + 2)) (measurable_cosPow q)
    (abs_cosPow_le _) (abs_cosPow_le _) (fun t ht => cosPow_of_not_lt ht) u
  have e2 : ∫ x, (-M ^ 2 * (cosPow (q + 2) (x - u) * cosPow (q + 2) (x - v)) +
        M * (q + 1) * (cosPow (q + 2) (x - u) * cosPow q (x - v))) =
      ∫ x in (v - π / 2)..(v + π / 2), cosPow (q + 2) (x - u) * s' x :=
    integral_window_congr (fun x hx => by simp [cosPow_of_not_lt hx])
      fun x hx => by
        rw [cosPow_of_lt (M := q + 2) (t := x - v) hx, cosPow_of_lt (M := q) (t := x - v) hx]
        simp only [hs']
        ring
  rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
    integral_const_mul] at e2
  rw [e1]
  linarith

lemma integral_dcosPow_one_self (u : ℝ) :
    ∫ x, dcosPow 1 (x - u) * dcosPow 1 (x - u) = ∫ x, cosPow 1 (x - u) * cosPow 1 (x - u) := by
  rw [integral_window_congr (v := u) (G := fun x => sin (x - u) ^ 2)
      (fun x hx => by rw [dcosPow_of_not_lt hx, mul_zero])
      (fun x hx => by rw [dcosPow_of_lt hx]; simp; ring),
    integral_window_congr (v := u) (G := fun x => cos (x - u) ^ 2)
      (fun x hx => by rw [cosPow_of_not_lt hx, mul_zero])
      (fun x hx => by rw [cosPow_of_lt hx]; ring),
    intervalIntegral.integral_comp_sub_right (fun x => sin x ^ 2),
    intervalIntegral.integral_comp_sub_right (fun x => cos x ^ 2), integral_sin_sq, integral_cos_sq,
    show u - π / 2 - u = -(π / 2) by ring, show u + π / 2 - u = π / 2 by ring]
  simp

end KomornikLoreti
