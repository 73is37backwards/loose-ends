module

public import Mathlib

@[expose] public section

open MeasureTheory
namespace SteinerbergerSupport

/-- The cosine transform `z ↦ ∫ cos (z x) dμ(x)` of a measure on the line. -/
noncomputable def cosT (μ : Measure ℝ) (z : ℂ) : ℂ := ∫ x : ℝ, Complex.cos (z * x) ∂μ

theorem norm_cos_le_exp (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos, norm_div]
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simpa using neg_le_abs w.im)
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simpa using le_abs_self w.im)
  have h3 := norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-w * Complex.I))
  have h4 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h4]; linarith

theorem norm_sin_le_exp (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h := norm_cos_le_exp (w - Real.pi / 2)
  have h2 : (w - Real.pi / 2).im = w.im := by simp [← Complex.ofReal_ofNat, ← Complex.ofReal_div]
  rwa [Complex.cos_sub_pi_div_two, h2] at h

variable {μ : Measure ℝ} {r : ℝ}

theorem norm_kernel_le {x : ℝ} (hx : |x| ≤ r) (z : ℂ) :
    ‖Complex.cos (z * x)‖ ≤ Real.exp (r * |z.im|) := by
  refine (norm_cos_le_exp _).trans (Real.exp_le_exp.mpr ?_)
  have : (z * (x : ℂ)).im = z.im * x := by simp
  rw [this, abs_mul, mul_comm]
  gcongr

theorem integrable_kernel [IsFiniteMeasure μ] (h : ∀ᵐ x ∂μ, |x| ≤ r) (z : ℂ) :
    Integrable (fun x : ℝ => Complex.cos (z * x)) μ :=
  Integrable.of_bound (by fun_prop) _ (h.mono fun _ hx => norm_kernel_le hx z)

theorem norm_cosT_le [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, |x| ≤ r) (z : ℂ) :
    ‖cosT μ z‖ ≤ Real.exp (r * |z.im|) := by
  simpa [cosT] using norm_integral_le_of_norm_le_const (h.mono fun _ hx => norm_kernel_le hx z)

theorem cosT_zero [IsProbabilityMeasure μ] : cosT μ 0 = 1 := by simp [cosT]

theorem cosT_neg (z : ℂ) : cosT μ (-z) = cosT μ z := by simp [cosT]

theorem cosT_ofReal (a : ℝ) : cosT μ a = ((∫ x, Real.cos (a * x) ∂μ : ℝ) : ℂ) := by
  rw [cosT, ← integral_complex_ofReal]; simp

theorem hasDerivAt_cosT [IsFiniteMeasure μ] (h : ∀ᵐ x ∂μ, |x| ≤ r) (z : ℂ) :
    HasDerivAt (cosT μ) (∫ x : ℝ, -Complex.sin (z * x) * x ∂μ) z := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℂ)
    (F := fun z (x : ℝ) => Complex.cos (z * x)) (F' := fun z (x : ℝ) => -Complex.sin (z * x) * x)
    (bound := fun _ => Real.exp (r * (|z.im| + 1)) * r)
    (Metric.ball_mem_nhds z one_pos) (.of_forall fun _ => by fun_prop)
    (integrable_kernel h z) (by fun_prop) ?_ (integrable_const _) ?_).2
  · filter_upwards [h] with x hx w hw
    have hr : 0 ≤ r := (abs_nonneg x).trans hx
    rw [norm_mul, norm_neg]
    have h1 : ‖(x : ℂ)‖ ≤ r := by simpa using hx
    refine mul_le_mul ((norm_sin_le_exp _).trans (Real.exp_le_exp.mpr ?_)) h1 (norm_nonneg _)
      (Real.exp_pos _).le
    have h2 : (w * (x : ℂ)).im = w.im * x := by simp
    have h3 : |w.im| ≤ |z.im| + 1 := by
      have h4 : |(w - z).im| < 1 := (Complex.abs_im_le_norm _).trans_lt (by simpa [dist_eq_norm] using hw)
      have h5 := abs_sub_abs_le_abs_sub w.im z.im
      simp only [Complex.sub_im] at h4; linarith
    rw [h2, abs_mul, mul_comm]
    exact mul_le_mul hx h3 (abs_nonneg _) hr
  · refine .of_forall fun x w _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => w * (x : ℂ)) (x : ℂ) w := by
      simpa using (hasDerivAt_id w).mul_const (x : ℂ)
    exact h1.ccos

theorem differentiable_cosT [IsFiniteMeasure μ] (h : ∀ᵐ x ∂μ, |x| ≤ r) :
    Differentiable ℂ (cosT μ) := fun z => (hasDerivAt_cosT h z).differentiableAt

theorem deriv_cosT_zero [IsFiniteMeasure μ] (h : ∀ᵐ x ∂μ, |x| ≤ r) : deriv (cosT μ) 0 = 0 := by
  rw [(hasDerivAt_cosT h 0).deriv]; simp

theorem deriv2_cosT_zero [IsFiniteMeasure μ] (h : ∀ᵐ x ∂μ, |x| ≤ r) :
    deriv (deriv (cosT μ)) 0 = -((∫ x, x ^ 2 ∂μ : ℝ) : ℂ) := by
  have h0 : deriv (cosT μ) = fun z => ∫ x : ℝ, -Complex.sin (z * x) * x ∂μ :=
    funext fun z => (hasDerivAt_cosT h z).deriv
  have h1 : HasDerivAt (fun z : ℂ => ∫ x : ℝ, -Complex.sin (z * x) * x ∂μ)
      (∫ x : ℝ, -Complex.cos ((0 : ℂ) * x) * x * x ∂μ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℂ)
      (F := fun z (x : ℝ) => -Complex.sin (z * x) * x)
      (F' := fun z (x : ℝ) => -Complex.cos (z * x) * x * x)
      (bound := fun _ => Real.exp (r * 1) * r * r)
      (Metric.ball_mem_nhds 0 one_pos) (.of_forall fun _ => by fun_prop)
      (by simp) (by fun_prop) ?_ (integrable_const _) ?_).2
    · filter_upwards [h] with x hx w hw
      have hr : 0 ≤ r := (abs_nonneg x).trans hx
      have h1 : ‖(x : ℂ)‖ ≤ r := by simpa using hx
      have h4 : |w.im| ≤ 1 := (Complex.abs_im_le_norm _).trans (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw))
      have h5 : ‖Complex.cos (w * x)‖ ≤ Real.exp (r * 1) :=
        (norm_kernel_le hx w).trans (Real.exp_le_exp.mpr (by gcongr))
      rw [norm_mul, norm_mul, norm_neg]
      gcongr
    · refine .of_forall fun x w _ => ?_
      have h1 : HasDerivAt (fun w : ℂ => w * (x : ℂ)) (x : ℂ) w := by
        simpa using (hasDerivAt_id w).mul_const (x : ℂ)
      convert (h1.csin.neg).mul_const (x : ℂ) using 1
      ring
  rw [h0, h1.deriv, ← integral_complex_ofReal, ← integral_neg]
  congr 1; ext x; simp; ring

end SteinerbergerSupport
