module

public import problems.homogeneous_finite_sections.lean.Basic

/-!
# Homogeneous kernels as convolution kernels

The substitution `x = a * exp s` turns the operator with a kernel homogeneous of degree `-1` on
`L_p(a, b)` into a convolution operator on `L_p(0, log (b / a))`. The moments of the convolution
kernel are logarithmic moments of `K 1 t * t ^ (-1 / p)`.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

namespace HomogeneousSections

/-- The convolution kernel associated with a homogeneous kernel `K`. -/
noncomputable def logKernel (q : ℝ) (K : ℝ → ℝ → ℝ) (u : ℝ) : ℝ :=
  K 1 (Real.exp (-u)) * Real.exp (-u / q)

/-- The kernel `logKernel q K` is measurable when `K` is. -/
theorem measurable_logKernel {q : ℝ} {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K)) :
    Measurable (logKernel q K) := by
  have h : Measurable fun u : ℝ => K 1 (Real.exp (-u)) :=
    hK.comp (f := fun u : ℝ => ((1 : ℝ), Real.exp (-u))) (by fun_prop)
  exact h.mul (by fun_prop)

private lemma image_mul_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun s => a * exp s) '' Ioo 0 (log (b / a)) = Ioo a b := by
  have hba : 0 < b / a := div_pos hb ha
  ext x
  constructor
  · rintro ⟨s, ⟨hs0, hsL⟩, rfl⟩
    have h1 : 1 < exp s := one_lt_exp_iff.2 hs0
    have h2 : exp s < b / a := (lt_log_iff_exp_lt hba).1 hsL
    rw [lt_div_iff₀ ha] at h2
    refine ⟨lt_mul_of_one_lt_right ha h1, ?_⟩
    show a * exp s < b
    rwa [mul_comm]
  · rintro ⟨hax, hxb⟩
    have hx : 0 < x := ha.trans hax
    refine ⟨log (x / a), ⟨log_pos ((one_lt_div ha).2 hax), ?_⟩, ?_⟩
    · exact log_lt_log (div_pos hx ha) (div_lt_div_of_pos_right hxb ha)
    · simp only [exp_log (div_pos hx ha)]
      field_simp

private lemma lintegral_exp_subst {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo a b, g x =
      ∫⁻ s in Ioo 0 (log (b / a)), ENNReal.ofReal (a * exp s) * g (a * exp s) := by
  rw [← image_mul_exp ha hb, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun s => a * exp s) (fun s _ => ((hasDerivAt_exp s).const_mul a).hasDerivWithinAt)
    (fun s _ t _ h => exp_injective (mul_left_cancel₀ ha.ne' h))]
  refine lintegral_congr fun s => ?_
  rw [abs_of_pos (mul_pos ha (exp_pos s))]

private lemma ofReal_rpow_inv_rpow {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    ENNReal.ofReal (x ^ (1 / p)) ^ p = ENNReal.ofReal x := by
  rw [ENNReal.ofReal_rpow_of_pos (rpow_pos_of_pos hx _), ← rpow_mul hx.le,
    one_div_mul_cancel hp.ne', rpow_one]

private lemma kernel_identity {p q a : ℝ} (hpq : p.HolderConjugate q) {K : ℝ → ℝ → ℝ}
    (hom : ∀ t x y, 0 < t → 0 < x → 0 < y → K (t * x) (t * y) = K x y / t) (ha : 0 < a)
    (s t : ℝ) :
    logKernel q K (s - t) * (a * exp t) ^ (1 / p) =
      (a * exp s) ^ (1 / p) * (a * exp t * K (a * exp s) (a * exp t)) := by
  have hx : 0 < a * exp s := mul_pos ha (exp_pos s)
  have hK : K (a * exp s) (a * exp t) = K 1 (exp (t - s)) / (a * exp s) := by
    have h := hom (a * exp s) 1 (exp (t - s)) hx one_pos (exp_pos _)
    rwa [mul_one, mul_assoc, ← exp_add, add_sub_cancel] at h
  have hq : 1 / q = 1 - 1 / p := by
    have := hpq.inv_add_inv_eq_one
    rw [one_div, one_div]
    linarith
  have he : exp (-(s - t) / q) * exp (t * (1 / p)) =
      exp (s * (1 / p)) * (exp t / exp s) := by
    rw [← exp_sub, ← exp_add, ← exp_add, div_eq_mul_one_div _ q, hq]
    ring_nf
  have hc : a * exp t * (K 1 (exp (t - s)) / (a * exp s)) =
      K 1 (exp (t - s)) * (exp t / exp s) := by
    field_simp
  rw [hK, hc, logKernel, neg_sub s t, mul_rpow ha.le (exp_pos _).le,
    mul_rpow ha.le (exp_pos _).le, ← exp_mul, ← exp_mul, ← neg_sub s t]
  linear_combination (K 1 (exp (-(s - t))) * a ^ (1 / p)) * he

/-- The norm of a homogeneous kernel operator on `L_p(a, b)` is that of the associated
convolution operator on `L_p(0, log (b / a))`. -/
theorem opNorm_eq_convNorm {p q : ℝ} (hpq : p.HolderConjugate q) {K : ℝ → ℝ → ℝ}
    (hK : Measurable (Function.uncurry K))
    (hom : ∀ t x y, 0 < t → 0 < x → 0 < y → K (t * x) (t * y) = K x y / t)
    (hK0 : ∀ x y, 0 < x → 0 < y → 0 ≤ K x y) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    opNorm p (Ioo a b) K = convNorm p (logKernel q K) (Real.log (b / a)) := by
  have hb : 0 < b := ha.trans hab
  have hp : 0 < p := hpq.pos
  -- The identity holds for every kernel; `hK` records that `logKernel q K` is measurable.
  have _ : Measurable (logKernel q K) := measurable_logKernel hK
  have hx : ∀ s, 0 < a * exp s := fun s => mul_pos ha (exp_pos s)
  let Φ : (ℝ → ℝ≥0∞) → ℝ → ℝ≥0∞ := fun f s =>
    f (a * exp s) * ENNReal.ofReal ((a * exp s) ^ (1 / p))
  have hΦ : ∀ f : ℝ → ℝ≥0∞, Measurable f → Measurable (Φ f) := fun f hf => by
    simp only [Φ]
    fun_prop
  have hnorm : ∀ f : ℝ → ℝ≥0∞,
      ∫⁻ y in Ioo a b, f y ^ p = ∫⁻ t in Ioo 0 (log (b / a)), Φ f t ^ p := fun f => by
    rw [lintegral_exp_subst ha hb]
    refine lintegral_congr fun t => ?_
    simp only [Φ]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ofReal_rpow_inv_rpow hp (hx t), mul_comm]
  have hinner : ∀ f : ℝ → ℝ≥0∞, Measurable f → ∀ s,
      ∫⁻ t in Ioo 0 (log (b / a)), ENNReal.ofReal (logKernel q K (s - t)) * Φ f t =
        ENNReal.ofReal ((a * exp s) ^ (1 / p)) *
          ∫⁻ y in Ioo a b, ENNReal.ofReal (K (a * exp s) y) * f y := fun f hf s => by
    rw [lintegral_exp_subst ha hb, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t => ?_
    have hk : 0 ≤ logKernel q K (s - t) :=
      mul_nonneg (hK0 _ _ one_pos (exp_pos _)) (exp_pos _).le
    have key : ENNReal.ofReal (logKernel q K (s - t)) *
        ENNReal.ofReal ((a * exp t) ^ (1 / p)) =
        ENNReal.ofReal ((a * exp s) ^ (1 / p)) *
          (ENNReal.ofReal (a * exp t) * ENNReal.ofReal (K (a * exp s) (a * exp t))) := by
      rw [← ENNReal.ofReal_mul hk, kernel_identity hpq hom ha,
        ENNReal.ofReal_mul (rpow_nonneg (hx s).le _), ENNReal.ofReal_mul (hx t).le]
    simp only [Φ]
    rw [mul_left_comm, key]
    ring
  have houter : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ x in Ioo a b, (∫⁻ y in Ioo a b, ENNReal.ofReal (K x y) * f y) ^ p =
        ∫⁻ s in Ioo 0 (log (b / a)), (∫⁻ t in Ioo 0 (log (b / a)),
          ENNReal.ofReal (logKernel q K (s - t)) * Φ f t) ^ p := fun f hf => by
    rw [lintegral_exp_subst ha hb]
    refine lintegral_congr fun s => ?_
    rw [hinner f hf s, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ofReal_rpow_inv_rpow hp (hx s)]
  unfold convNorm opNorm
  congr 1
  ext C
  constructor
  · intro h F hF
    let f : ℝ → ℝ≥0∞ := fun y => F (log (y / a)) * ENNReal.ofReal (y ^ (-(1 / p)))
    have hf : Measurable f := by
      simp only [f]
      fun_prop
    have hF' : Φ f = F := by
      funext s
      have h1 : log (a * exp s / a) = s := by
        rw [mul_div_cancel_left₀ _ ha.ne', log_exp]
      simp only [Φ, f, h1]
      rw [mul_assoc, ← ENNReal.ofReal_mul (rpow_nonneg (hx s).le _), ← rpow_add (hx s),
        neg_add_cancel, rpow_zero, ENNReal.ofReal_one, mul_one]
    have := h f hf
    rwa [houter f hf, hnorm f, hF'] at this
  · intro h f hf
    rw [houter f hf, hnorm f]
    exact h (Φ f) (hΦ f hf)

private lemma image_exp_neg : (fun u : ℝ => exp (-u)) '' univ = Ioi 0 := by
  rw [image_univ]
  exact (neg_surjective.range_comp exp).trans range_exp

private lemma hasDerivAt_exp_neg (u : ℝ) :
    HasDerivAt (fun u : ℝ => exp (-u)) (-exp (-u)) u := by
  simpa using (hasDerivAt_neg u).exp

private lemma injective_exp_neg : Function.Injective fun u : ℝ => exp (-u) :=
  exp_injective.comp neg_injective

private lemma moment_integrand {p q : ℝ} (hpq : p.HolderConjugate q) (K : ℝ → ℝ → ℝ) (j : ℕ)
    (u : ℝ) :
    |(-exp (-u))| • (log (exp (-u)) ^ j * (K 1 (exp (-u)) * exp (-u) ^ (-1 / p))) =
      (-1) ^ j * (u ^ j * logKernel q K u) := by
  have hq : 1 / q = 1 - 1 / p := by
    have := hpq.inv_add_inv_eq_one
    rw [one_div, one_div]
    linarith
  have he : exp (-u) * exp (-u * (-1 / p)) = exp (-u / q) := by
    rw [← exp_add, div_eq_mul_one_div (-u) q, hq]
    ring_nf
  rw [abs_neg, abs_of_pos (exp_pos _), smul_eq_mul, log_exp, ← exp_mul, neg_pow u, logKernel,
    ← he]
  ring

/-- Moments of `logKernel q K` are logarithmic moments of `K 1 t * t ^ (-1 / p)`. -/
theorem integral_logKernel {p q : ℝ} (hpq : p.HolderConjugate q) {K : ℝ → ℝ → ℝ} (j : ℕ) :
    ∫ u, u ^ j * logKernel q K u =
      (-1) ^ j * ∫ t in Ioi (0 : ℝ), Real.log t ^ j * (K 1 t * t ^ (-1 / p)) := by
  rw [← image_exp_neg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ => (hasDerivAt_exp_neg u).hasDerivWithinAt) injective_exp_neg.injOn,
    setIntegral_univ]
  simp only [moment_integrand hpq]
  rw [integral_const_mul, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Finiteness of a moment of `logKernel q K` in terms of the original kernel. -/
theorem integrable_logKernel_iff {p q : ℝ} (hpq : p.HolderConjugate q) {K : ℝ → ℝ → ℝ} (j : ℕ) :
    Integrable (fun u => u ^ j * logKernel q K u) ↔
      IntegrableOn (fun t => Real.log t ^ j * (K 1 t * t ^ (-1 / p))) (Ioi 0) := by
  rw [← image_exp_neg, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun u _ => (hasDerivAt_exp_neg u).hasDerivWithinAt) injective_exp_neg.injOn,
    integrableOn_univ]
  simp only [moment_integrand hpq]
  exact (integrable_const_mul_iff (IsUnit.pow j (isUnit_one.neg)) _).symm

end HomogeneousSections
