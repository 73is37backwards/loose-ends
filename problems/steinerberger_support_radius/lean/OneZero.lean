module

public import problems.steinerberger_support_radius.lean.Basic

@[expose] public section

open MeasureTheory
namespace SteinerbergerSupport

theorem one_sub_le_exp_mul_cos {k w : ℝ} (hk : 0 ≤ k) (hkw : k ≤ w) :
    1 - w ≤ Real.exp (-w) * Real.cos k := by
  have hw : 0 ≤ w := hk.trans hkw
  have hc : 1 - w ^ 2 / 2 ≤ Real.cos k := by
    have := Real.one_sub_sq_div_two_le_cos (x := k)
    nlinarith
  have hprod : Real.exp (-w) * Real.exp w = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-w)
  rcases le_or_gt w 1 with h1 | h1
  · have hb := Real.exp_bound' hw h1 (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb
    have h2 : (1 - w) * Real.exp w ≤ 1 - w ^ 2 / 2 := by
      have h3 := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h1)
      refine h3.trans ?_
      nlinarith [pow_nonneg hw 3, pow_nonneg hw 4]
    have h4 := mul_le_mul_of_nonneg_left (h2.trans hc) hpos.le
    calc 1 - w = Real.exp (-w) * ((1 - w) * Real.exp w) := by
          rw [mul_left_comm, hprod, mul_one]
      _ ≤ _ := h4
  · rcases le_or_gt (w ^ 2) 2 with h2 | h2
    · have : 0 ≤ Real.exp (-w) * Real.cos k := mul_nonneg hpos.le (by linarith)
      linarith
    · have h3 := Real.quadratic_le_exp_of_nonneg hw
      have h4 : Real.exp (-w) ≤ w - 1 := by
        have h5 : 1 ≤ (w - 1) * Real.exp w := by nlinarith
        calc Real.exp (-w) = Real.exp (-w) * 1 := by ring
          _ ≤ Real.exp (-w) * ((w - 1) * Real.exp w) := by gcongr
          _ = w - 1 := by rw [mul_left_comm, hprod, mul_one]
      have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos k) hpos.le
      linarith

theorem sq_le_exp {q : ℝ} (hq : 0 ≤ q) : q ^ 2 ≤ Real.exp q := by
  have h := Real.quadratic_le_exp_of_nonneg (x := q / 2) (by positivity)
  have h1 : q ≤ Real.exp (q / 2) := by nlinarith [sq_nonneg (q - 2)]
  calc q ^ 2 ≤ Real.exp (q / 2) ^ 2 := by gcongr
    _ = Real.exp q := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- The test function used in the one-zero estimate. -/
noncomputable def ker (p q s : ℝ) : ℝ :=
  Real.exp (-(q * (1 - s))) * Real.cos (p * (1 - s)) +
    Real.exp (-(q * (1 + s))) * Real.cos (p * (1 + s))

theorem ker_lower {p q s : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hs : |s| ≤ 1) :
    1 - p ^ 2 / q ^ 2 ≤ q * (1 - s ^ 2) + ker p q s := by
  wlog h0 : 0 ≤ s generalizing s
  · have := this (s := -s) (by simpa using hs) (by linarith)
    simp only [ker, neg_sq, sub_neg_eq_add, ← sub_eq_add_neg] at this ⊢
    linarith
  have h1 : s ≤ 1 := (abs_le.mp hs).2
  have hq : 1 ≤ q := hp.trans hpq
  have a := one_sub_le_exp_mul_cos (k := p * (1 - s)) (w := q * (1 - s))
    (mul_nonneg (by linarith) (by linarith)) (mul_le_mul_of_nonneg_right hpq (by linarith))
  have b : -Real.exp (-q) ≤ Real.exp (-(q * (1 + s))) * Real.cos (p * (1 + s)) := by
    have h2 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (p * (1 + s)))
      (Real.exp_pos (-(q * (1 + s)))).le
    have h3 : Real.exp (-(q * (1 + s))) ≤ Real.exp (-q) := by
      apply Real.exp_le_exp.mpr; nlinarith
    linarith
  have c : Real.exp (-q) ≤ p ^ 2 / q ^ 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have hp2 : 1 ≤ p ^ 2 := one_le_pow₀ hp
    have h4 := mul_le_mul_of_nonneg_right hp2 (Real.exp_pos q).le
    linarith [sq_le_exp (q := q) (by linarith)]
  unfold ker
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ q) h0) (by linarith : (0:ℝ) ≤ 1 - s)]

theorem ker_eq (p q s : ℝ) :
    ker p q s = (2 * Complex.exp (((p : ℂ) + q * Complex.I) * Complex.I) *
      Complex.cos (((p : ℂ) + q * Complex.I) * s)).re := by
  have h : 2 * Complex.exp (((p : ℂ) + q * Complex.I) * Complex.I) *
      Complex.cos (((p : ℂ) + q * Complex.I) * s) =
      Complex.exp (((-(q * (1 + s)) : ℝ) : ℂ) + ((p * (1 + s) : ℝ) : ℂ) * Complex.I) +
      Complex.exp (((-(q * (1 - s)) : ℝ) : ℂ) + ((p * (1 - s) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cos]
    rw [show 2 * Complex.exp (((p : ℂ) + q * Complex.I) * Complex.I) *
      ((Complex.exp (((p : ℂ) + q * Complex.I) * s * Complex.I) +
        Complex.exp (-(((p : ℂ) + q * Complex.I) * s) * Complex.I)) / 2) =
      Complex.exp (((p : ℂ) + q * Complex.I) * Complex.I) *
        Complex.exp (((p : ℂ) + q * Complex.I) * s * Complex.I) +
      Complex.exp (((p : ℂ) + q * Complex.I) * Complex.I) *
        Complex.exp (-(((p : ℂ) + q * Complex.I) * s) * Complex.I) by ring,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> push_cast <;> ring_nf <;> rw [Complex.I_sq] <;> ring
  rw [h, Complex.add_re, Complex.exp_re, Complex.exp_re]
  simp [ker]; ring

variable {μ : Measure ℝ}

theorem cosT_conj (z : ℂ) : cosT μ (starRingEnd ℂ z) = starRingEnd ℂ (cosT μ z) := by
  rw [cosT, cosT, ← integral_conj]
  congr 1; ext x
  rw [← Complex.cos_conj]; simp

theorem cosT_abs_eq_zero {z : ℂ} (hz : cosT μ z = 0) :
    cosT μ ((|z.re| : ℝ) + (|z.im| : ℝ) * Complex.I) = 0 := by
  have hc : cosT μ (starRingEnd ℂ z) = 0 := by rw [cosT_conj, hz, map_zero]
  rcases abs_cases z.re with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases z.im with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rw [h1, h2]
  · rwa [Complex.re_add_im]
  · convert hc using 2; apply Complex.ext <;> simp
  · rw [← cosT_neg]; convert hc using 2; apply Complex.ext <;> simp
  · rw [← cosT_neg]; convert hz using 2; apply Complex.ext <;> simp

theorem one_le_of_zero [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, |x| ≤ 1) {p q : ℝ} (hp : 0 ≤ p)
    (hz : cosT μ (p + q * Complex.I) = 0) : 1 ≤ p := by
  by_contra! hp1
  have hi := integrable_kernel h ((p : ℂ) + q * Complex.I)
  have h1 : ∀ᵐ x ∂μ, Real.cos 1 ≤ (Complex.cos (((p : ℂ) + q * Complex.I) * (x : ℝ))).re := by
    filter_upwards [h] with x hx
    have e : ((p : ℂ) + q * Complex.I) * (x : ℝ) = ((p * x : ℝ) : ℂ) + ((q * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have e2 : (Complex.cos (((p : ℂ) + q * Complex.I) * (x : ℝ))).re =
        Real.cos (p * x) * Real.cosh (q * x) := by
      rw [e, Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
        ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
      simp [-Complex.ofReal_mul, -Complex.ofReal_cos, -Complex.ofReal_cosh, -Complex.ofReal_sin,
        -Complex.ofReal_sinh]
    rw [e2]
    have h2 : |p * x| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hp]; nlinarith [abs_nonneg x]
    have h3 : Real.cos 1 ≤ Real.cos (p * x) := by
      rw [← Real.cos_abs (p * x)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three]) h2
    nlinarith [Real.one_le_cosh (q * x), Real.cos_one_pos]
  have h2 := integral_mono_ae (integrable_const (Real.cos 1)) hi.re h1
  have h3 : ∫ x, (Complex.cos (((p : ℂ) + q * Complex.I) * (x : ℝ))).re ∂μ = 0 := by
    have := integral_re hi
    simp only [RCLike.re_to_complex] at this
    rw [this]; change (cosT μ _).re = 0; rw [hz]; simp
  have h4 : Real.cos 1 ≤ 0 := by
    calc Real.cos 1 = ∫ _x, Real.cos 1 ∂μ := by simp
      _ ≤ _ := h2
      _ = 0 := h3
  linarith [Real.cos_one_pos]

theorem integrable_sq [IsFiniteMeasure μ] (h : ∀ᵐ x ∂μ, |x| ≤ 1) :
    Integrable (fun x : ℝ => x ^ 2) μ :=
  Integrable.of_bound (by fun_prop) 1 (h.mono fun x hx => by
    simpa using hx)

theorem second_moment_le_one [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, |x| ≤ 1) :
    ∫ x, x ^ 2 ∂μ ≤ 1 := by
  have := integral_mono_ae (integrable_sq h) (integrable_const 1)
    (h.mono fun x hx => (by simpa using hx : x ^ 2 ≤ 1))
  simpa using this

/-- A nonreal zero with `|Im z| > |Re z|` forces a definite defect in the second moment. -/
theorem one_zero [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, |x| ≤ 1) {z : ℂ} (hz : cosT μ z = 0) :
    z.im ^ 2 - z.re ^ 2 ≤ (1 - ∫ x, x ^ 2 ∂μ) * |z.im| * (z.re ^ 2 + z.im ^ 2) := by
  have hm := second_moment_le_one h
  have hz' := cosT_abs_eq_zero hz
  rw [← sq_abs z.re, ← sq_abs z.im]
  set p := |z.re| with hpdef
  set q := |z.im| with hqdef
  have hp0 : 0 ≤ p := abs_nonneg _
  have hq0 : 0 ≤ q := abs_nonneg _
  rcases le_or_gt q p with hqp | hpq
  · have : 0 ≤ (1 - ∫ x, x ^ 2 ∂μ) * q * (p ^ 2 + q ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith) hq0) (by positivity)
    nlinarith
  have hp : 1 ≤ p := one_le_of_zero h hp0 hz'
  have hq : 0 < q := by linarith
  have hi := (integrable_kernel h ((p : ℂ) + q * Complex.I)).const_mul
    (2 * Complex.exp (((p : ℂ) + q * Complex.I) * Complex.I))
  have hker : ∫ x, ker p q x ∂μ = 0 := by
    simp_rw [ker_eq]
    have := integral_re hi
    simp only [RCLike.re_to_complex] at this
    rw [this, integral_const_mul]; change (_ * cosT μ _).re = 0; rw [hz']; simp
  have hik : Integrable (fun x => ker p q x) μ := by
    simp_rw [ker_eq]; exact hi.re
  have hi2 : Integrable (fun x : ℝ => q * (1 - x ^ 2)) μ :=
    ((integrable_const 1).sub (integrable_sq h)).const_mul q
  have h5 := integral_mono_ae (g := fun x => q * (1 - x ^ 2) + ker p q x)
    (integrable_const (1 - p ^ 2 / q ^ 2)) (hi2.add hik) (h.mono fun x hx => ker_lower hp hpq.le hx)
  have h6 : 1 - p ^ 2 / q ^ 2 ≤ q * (1 - ∫ x, x ^ 2 ∂μ) := by
    have e : ∫ x, (q * (1 - x ^ 2) + ker p q x) ∂μ = q * (1 - ∫ x, x ^ 2 ∂μ) := by
      rw [integral_add hi2 hik, hker, integral_const_mul,
        integral_sub (integrable_const 1) (integrable_sq h)]
      simp
    rw [e] at h5; simpa using h5
  have h7 : q ^ 2 - p ^ 2 ≤ q * (1 - ∫ x, x ^ 2 ∂μ) * q ^ 2 := by
    have := mul_le_mul_of_nonneg_right h6 (sq_nonneg q)
    rwa [sub_mul, div_mul_cancel₀ _ (by positivity), one_mul] at this
  have h8 : 0 ≤ q * (1 - ∫ x, x ^ 2 ∂μ) * p ^ 2 :=
    mul_nonneg (mul_nonneg hq0 (by linarith)) (sq_nonneg p)
  nlinarith

end SteinerbergerSupport
