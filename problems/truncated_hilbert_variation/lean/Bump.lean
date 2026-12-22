module

public import problems.truncated_hilbert_variation.lean.Trig

/-!
# A bump orthogonal to polynomials with small total variation

`bump m (sin t) = cos t ^ 3 * osc m t` on `[-1, 1]`, extended by zero.  It is continuously
differentiable, orthogonal to all polynomials of degree at most `2 m`, has total variation bounded
independently of `m`, and its squared `L²` norm is at least a multiple of `1 / m`.
-/

@[expose] public section

open MeasureTheory Set Real Filter
open scoped Interval Topology

namespace TruncatedHilbert

/-- The factor in the derivative of `cos ^ 3 * osc m` that remains after removing `cos ^ 2`. -/
noncomputable def amp (m : ℕ) (t : ℝ) : ℝ := -3 * sin t * osc m t + cos t * osc' m t

/-- The bump on the line, supported in `[-1, 1]`. -/
noncomputable def bump (m : ℕ) (v : ℝ) : ℝ := √(1 - v ^ 2) ^ 3 * osc m (arcsin v)

/-- The derivative of `bump m`. -/
noncomputable def bump' (m : ℕ) (v : ℝ) : ℝ := √(1 - v ^ 2) * amp m (arcsin v)

lemma continuous_amp (m : ℕ) : Continuous (amp m) := by
  have := continuous_osc m; have := continuous_osc' m; unfold amp; fun_prop

lemma continuous_bump (m : ℕ) : Continuous (bump m) := by
  have := continuous_osc m; have := continuous_arcsin; unfold bump; fun_prop

lemma continuous_bump' (m : ℕ) : Continuous (bump' m) := by
  have := continuous_amp m; have := continuous_arcsin; unfold bump'; fun_prop

lemma bump_eq_zero {m : ℕ} {v : ℝ} (hv : 1 ≤ |v|) : bump m v = 0 := by
  have : 1 - v ^ 2 ≤ 0 := by have := (one_le_sq_iff_one_le_abs v).2 hv; linarith
  simp [bump, sqrt_eq_zero_of_nonpos this]

lemma bump'_eq_zero {m : ℕ} {v : ℝ} (hv : 1 ≤ |v|) : bump' m v = 0 := by
  have : 1 - v ^ 2 ≤ 0 := by have := (one_le_sq_iff_one_le_abs v).2 hv; linarith
  simp [bump', sqrt_eq_zero_of_nonpos this]

lemma hasDerivAt_bump (m : ℕ) (v : ℝ) : HasDerivAt (bump m) (bump' m v) v := by
  rcases lt_trichotomy |v| 1 with hv | hv | hv
  · -- the interior: chain rule
    obtain ⟨h1, h2⟩ := abs_lt.1 hv
    have hs : 0 < √(1 - v ^ 2) := by
      have := (sq_lt_one_iff_abs_lt_one v).2 hv
      exact sqrt_pos.2 (by linarith)
    have hψ : HasDerivAt (fun t => cos t ^ 3 * osc m t) (cos (arcsin v) ^ 2 * amp m (arcsin v))
        (arcsin v) := by
      refine (((hasDerivAt_cos _).pow 3).mul (hasDerivAt_osc m _)).congr_deriv ?_
      simp only [amp, Pi.pow_apply]; push_cast; ring
    have h := hψ.comp v (hasDerivAt_arcsin h1.ne' h2.ne)
    have e : bump m = (fun t => cos t ^ 3 * osc m t) ∘ arcsin := by
      funext w; simp [bump, cos_arcsin]
    rw [e]
    refine h.congr_deriv ?_
    rw [cos_arcsin, bump']; field_simp
  · -- the endpoints
    have hv2 : v ^ 2 = 1 := by rw [← sq_abs, hv, one_pow]
    rw [bump'_eq_zero hv.ge, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff_exists_eq_mul]
    refine ⟨fun w => -(√(1 - w ^ 2) * (v + w) * osc m (arcsin w)), ?_, ?_⟩
    · have hc : Continuous fun w => -(√(1 - w ^ 2) * (v + w) * osc m (arcsin w)) := by
        have := continuous_osc m; have := continuous_arcsin; fun_prop
      have := hc.tendsto v
      simpa [hv2] using this
    · refine Eventually.of_forall fun w => ?_
      have h3 : √(1 - w ^ 2) ^ 3 = √(1 - w ^ 2) * (1 - w ^ 2) := by
        rcases le_total 0 (1 - w ^ 2) with h | h
        · rw [pow_succ', sq_sqrt h]
        · simp [sqrt_eq_zero_of_nonpos h]
      simp only [Pi.mul_apply, bump_eq_zero hv.ge, smul_zero, sub_zero]
      rw [bump, h3, ← hv2]; ring
  · -- the exterior
    rw [bump'_eq_zero hv.le]
    refine (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hv] with w hw
    exact bump_eq_zero (le_of_lt hw)

/-- The substitution `v = sin t`. -/
lemma integral_comp_sin {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ v in (-1)..1, F v = ∫ t in (-(π / 2))..(π / 2), F (sin t) * cos t := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := -(π / 2)) (b := π / 2) (f := sin)
    (f' := cos) (g := F) (fun t _ => hasDerivAt_sin t) continuous_cos.continuousOn hF
  simp only [sin_neg, sin_pi_div_two] at h
  rw [← h]; rfl

lemma bump_sin {m : ℕ} {t : ℝ} (ht : t ∈ Icc (-(π / 2)) (π / 2)) :
    bump m (sin t) = cos t ^ 3 * osc m t := by
  rw [bump, ← cos_arcsin, arcsin_sin ht.1 ht.2]

lemma bump'_sin {m : ℕ} {t : ℝ} (ht : t ∈ Icc (-(π / 2)) (π / 2)) :
    bump' m (sin t) = cos t * amp m t := by
  rw [bump', ← cos_arcsin, arcsin_sin ht.1 ht.2]

private lemma neg_half_le : -(π / 2) ≤ π / 2 := by linarith [pi_pos]

/-- `bump m` is orthogonal to the monomials of degree at most `2 m`. -/
lemma integral_bump_mul_pow (m : ℕ) {k : ℕ} (hk : k ≤ 2 * m) :
    ∫ v in (-1)..1, bump m v * v ^ k = 0 := by
  have hb := continuous_bump m
  have ho := continuous_osc m
  set T : ℝ → ℝ := fun t => osc m t * cos t ^ 4 * sin t ^ k with hT
  have hTc : Continuous T := by rw [hT]; fun_prop
  have hper : Function.Periodic T (2 * π) := by
    intro t
    have h1 := osc_periodic m t
    simp only [hT, h1, cos_add_two_pi, sin_add_two_pi]
  have hrefl : ∀ t, T (π - t) = T t := by
    intro t; simp only [hT, osc_reflect, cos_pi_sub, sin_pi_sub]; ring
  have e1 : ∫ v in (-1)..1, bump m v * v ^ k = ∫ t in (-(π / 2))..(π / 2), T t := by
    rw [integral_comp_sin (by fun_prop)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le neg_half_le] at ht
    simp only [bump_sin ht, hT]; ring
  have e2 : ∫ t in (π / 2)..(3 * π / 2), T t = ∫ t in (-(π / 2))..(π / 2), T t := by
    have := intervalIntegral.integral_comp_sub_left (a := -(π / 2)) (b := π / 2) T π
    simp only [hrefl] at this
    rw [this]; congr 1 <;> ring
  have e3 : ∫ t in (-(π / 2))..(3 * π / 2), T t = 0 := by
    have := hper.intervalIntegral_add_eq (-(π / 2)) (-π)
    rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring, show -π + 2 * π = π by ring] at this
    rw [this]; exact integral_osc_mul m hk
  rw [← intervalIntegral.integral_add_adjacent_intervals (hTc.intervalIntegrable _ (π / 2))
    (hTc.intervalIntegrable _ _), e2] at e3
  rw [e1]; linarith

lemma abs_osc_le (m : ℕ) (t : ℝ) : |osc m t| ≤ kernel m t ^ 2 := by
  rw [osc, abs_mul, abs_of_nonneg (sq_nonneg (kernel m t))]
  exact mul_le_of_le_one_left (sq_nonneg _) (abs_cos_le_one _)

lemma abs_osc'_le (m : ℕ) (t : ℝ) :
    |osc' m t| ≤ 6 * deg m * kernel m t ^ 2 + 2 * |kernel m t| * |kernel' m t| := by
  have hd := deg_pos m
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (kernel m t)),
      abs_of_pos (by positivity : 0 < 6 * deg m)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) (abs_sin_le_one _)) (sq_nonneg _)
  · rw [abs_mul, abs_mul, abs_mul, abs_two]
    exact mul_le_of_le_one_left (by positivity) (abs_cos_le_one _)

lemma abs_amp_le (m : ℕ) (t : ℝ) :
    |amp m t| ≤ (3 + 6 * deg m) * kernel m t ^ 2 + 2 * |kernel m t| * |kernel' m t| := by
  have h1 : |-3 * sin t * osc m t| ≤ 3 * kernel m t ^ 2 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact mul_le_mul (mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _)) (abs_osc_le m t)
      (abs_nonneg _) (by norm_num)
  have h2 : |cos t * osc' m t| ≤ 6 * deg m * kernel m t ^ 2 + 2 * |kernel m t| * |kernel' m t| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (abs_osc'_le m t)
  calc |amp m t| ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

lemma sqrt_le_one' (v : ℝ) : √(1 - v ^ 2) ≤ 1 := by
  rw [sqrt_le_one]; linarith [sq_nonneg v]

lemma abs_bump'_le (m : ℕ) (v : ℝ) : |bump' m v| ≤ 11 * deg m := by
  have hd := one_le_deg m
  have hk := abs_kernel_le m (arcsin v)
  have hk' := abs_kernel'_le m (arcsin v)
  have h0 := abs_nonneg (kernel m (arcsin v))
  have h0' := abs_nonneg (kernel' m (arcsin v))
  have hsq : kernel m (arcsin v) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith
  rw [bump', abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  calc √(1 - v ^ 2) * |amp m (arcsin v)| ≤ |amp m (arcsin v)| :=
        mul_le_of_le_one_left (abs_nonneg _) (sqrt_le_one' v)
    _ ≤ _ := abs_amp_le m _
    _ ≤ (3 + 6 * deg m) * 1 + 2 * 1 * deg m := by gcongr
    _ ≤ 11 * deg m := by linarith

/-- The total variation of `bump m` is at most `22 π`. -/
lemma integral_abs_bump'_le (m : ℕ) : ∫ v in (-1)..1, |bump' m v| ≤ 22 * π := by
  have hd := deg_pos m
  have hd1 := one_le_deg m
  have hπ := pi_pos
  have ha := continuous_amp m
  have hk := continuous_kernel m
  have hk' := continuous_kernel' m
  set G : ℝ → ℝ := fun t => (3 + 7 * deg m) * kernel m t ^ 2 + 1 / deg m * kernel' m t ^ 2
  have hG : Continuous G := by fun_prop
  have hG0 : ∀ t, 0 ≤ G t := fun t => by positivity
  rw [integral_comp_sin (continuous_bump' m).abs]
  calc ∫ t in (-(π / 2))..(π / 2), |bump' m (sin t)| * cos t
      ≤ ∫ t in (-(π / 2))..(π / 2), G t := by
        refine intervalIntegral.integral_mono_on neg_half_le
          (Continuous.intervalIntegrable (by have := continuous_bump' m; fun_prop) _ _)
          (hG.intervalIntegrable _ _) fun t ht => ?_
        rw [bump'_sin ht, abs_mul]
        have hc := cos_nonneg_of_mem_Icc ht
        have hc1 := cos_le_one t
        have h1 : |cos t| * |amp m t| * cos t ≤ |amp m t| := by
          rw [abs_of_nonneg hc]
          have := abs_nonneg (amp m t)
          nlinarith [mul_nonneg this hc, mul_nonneg this (sub_nonneg.2 hc1)]
        have h2 : 2 * |kernel m t| * |kernel' m t| ≤
            deg m * kernel m t ^ 2 + 1 / deg m * kernel' m t ^ 2 := by
          rw [← sq_abs (kernel m t), ← sq_abs (kernel' m t)]
          have := sq_nonneg (deg m * |kernel m t| - |kernel' m t|)
          have h3 : 0 ≤ 1 / deg m * (deg m * |kernel m t| - |kernel' m t|) ^ 2 := by positivity
          have h4 : 1 / deg m * (deg m * |kernel m t| - |kernel' m t|) ^ 2 =
              deg m * |kernel m t| ^ 2 + 1 / deg m * |kernel' m t| ^ 2 -
                2 * |kernel m t| * |kernel' m t| := by field_simp; ring
          linarith
        have h5 := abs_amp_le m t
        simp only [G]; linarith
    _ ≤ ∫ t in (-π)..π, G t := by
        refine intervalIntegral.integral_mono_interval (by linarith) neg_half_le (by linarith)
          (Eventually.of_forall hG0) (hG.intervalIntegrable _ _)
    _ = (3 + 7 * deg m) * (∫ t in (-π)..π, kernel m t ^ 2) +
          1 / deg m * ∫ t in (-π)..π, kernel' m t ^ 2 := by
        rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
    _ ≤ (3 + 7 * deg m) * (2 * π / deg m) + 1 / deg m * (2 * π * deg m) := by
        gcongr
        · exact integral_kernel_sq_le m
        · exact integral_kernel'_sq_le m
    _ = 6 * π / deg m + 16 * π := by field_simp; ring
    _ ≤ 6 * π + 16 * π := by gcongr; exact div_le_self (by positivity) hd1
    _ = 22 * π := by ring

/-- The squared `L²` norm of `bump m` is at least a multiple of `1 / (2 m + 1)`. -/
lemma le_integral_bump_sq (m : ℕ) : 1 / (40000 * deg m) ≤ ∫ v in (-1)..1, bump m v ^ 2 := by
  have hd := deg_pos m
  have hd1 := one_le_deg m
  have hπ := pi_pos
  have ho := continuous_osc m
  set δ := π / 18 / deg m with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ π / 18 := div_le_self (by positivity) hd1
  rw [integral_comp_sin (by have := continuous_bump m; fun_prop)]
  calc 1 / (40000 * deg m) ≤ ∫ t in (-δ)..δ, (1 / 2 : ℝ) ^ 13 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hδ, div_le_iff₀ (by positivity)]
        field_simp
        nlinarith [pi_gt_three]
    _ ≤ ∫ t in (-δ)..δ, bump m (sin t) ^ 2 * cos t := by
        refine intervalIntegral.integral_mono_on (by linarith) (by simp)
          (Continuous.intervalIntegrable (by have := continuous_bump m; fun_prop) _ _)
          fun t ht => ?_
        have ht' : |t| ≤ δ := abs_le.2 ht
        rw [bump_sin ⟨by linarith [ht.1], by linarith [ht.2]⟩]
        have hc : 1 / 2 ≤ cos t := by
          rw [← cos_abs, ← cos_pi_div_three]
          exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (by linarith)
        have hk : 1 / 2 ≤ kernel m t := by
          refine half_le_kernel (ht'.trans ?_)
          rw [hδ]; gcongr; norm_num
        have hN : 1 / 2 ≤ cos ((6 * (2 * m + 1) : ℤ) * t) := by
          rw [← cos_abs, ← cos_pi_div_three]
          refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
          have h6 : ((6 * (2 * m + 1) : ℤ) : ℝ) = 6 * deg m := by unfold deg; push_cast; ring
          rw [h6, abs_mul, abs_of_pos (by positivity)]
          calc 6 * deg m * |t| ≤ 6 * deg m * δ := by gcongr
            _ = π / 3 := by rw [hδ]; field_simp; norm_num
        have hosc : (1 / 2 : ℝ) ^ 3 ≤ osc m t := by
          rw [osc]
          calc (1 / 2 : ℝ) ^ 3 = 1 / 2 * (1 / 2) ^ 2 := by norm_num
            _ ≤ _ := by gcongr
        calc (1 / 2 : ℝ) ^ 13 = ((1 / 2) ^ 3 * (1 / 2) ^ 3) ^ 2 * (1 / 2) := by norm_num
          _ ≤ (cos t ^ 3 * osc m t) ^ 2 * cos t := by gcongr
    _ ≤ ∫ t in (-(π / 2))..(π / 2), bump m (sin t) ^ 2 * cos t := by
        refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) ?_
          (Continuous.intervalIntegrable (by have := continuous_bump m; fun_prop) _ _)
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun t ht =>
          mul_nonneg (sq_nonneg _) (cos_nonneg_of_mem_Icc ⟨ht.1.le, ht.2⟩)

end TruncatedHilbert
