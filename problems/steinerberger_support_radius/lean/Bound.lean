module

public import problems.steinerberger_support_radius.lean.OneZero
public import problems.steinerberger_support_radius.lean.Budget

@[expose] public section

open MeasureTheory
namespace SteinerbergerSupport

theorem one_div_sq_re (w : ℂ) : ((1 : ℂ) / w ^ 2).re = (w.re ^ 2 - w.im ^ 2) / ‖w‖ ^ 4 := by
  have h : ‖w‖ ^ 4 = Complex.normSq (w ^ 2) := by
    rw [← Complex.sq_norm, norm_pow]; ring
  rw [h, one_div, Complex.inv_re]
  congr 1
  simp [pow_two]

theorem Splits.neg {F G : ℂ → ℂ} {R : ℝ} {n : ℕ} {f : Fin n → ℂ} (h : Splits F R n f G)
    (he : ∀ z, F (-z) = F z) : Splits F R n (fun k => -f k) (fun z => G (-z)) := by
  refine ⟨h.1.comp differentiable_neg, fun k => ?_, fun z => ?_⟩
  · simpa using h.2.1 k
  · rw [← he z, h.2.2 (-z)]
    simp [neg_div, div_neg]

variable {μ : Measure ℝ}

theorem one_le_norm_cosT_imag [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, |x| ≤ 1) (e : ℝ) :
    1 ≤ ‖cosT μ (e * Complex.I)‖ := by
  have hi := integrable_kernel h ((e : ℂ) * Complex.I)
  have e1 : ∀ x : ℝ, Complex.cos ((e : ℂ) * Complex.I * x) = ((Real.cosh (e * x) : ℝ) : ℂ) := by
    intro x
    rw [show (e : ℂ) * Complex.I * x = ((e * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.cos_mul_I, Complex.ofReal_cosh]
  have h2 : cosT μ (e * Complex.I) = ((∫ x, Real.cosh (e * x) ∂μ : ℝ) : ℂ) := by
    rw [cosT, ← integral_complex_ofReal]; simp_rw [e1]
  have hi2 : Integrable (fun x : ℝ => Real.cosh (e * x)) μ := by
    simp_rw [e1] at hi
    exact hi.re
  have h3 : 1 ≤ ∫ x, Real.cosh (e * x) ∂μ := by
    simpa using integral_mono (integrable_const (1 : ℝ)) hi2 fun x => Real.one_le_cosh (e * x)
  rw [h2, Complex.norm_real]
  exact h3.trans (le_abs_self _)

theorem unit_bound_aux [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, |x| ≤ 1) (A : Finset ℝ)
    (hA : ∀ a ∈ A, 0 < a) (hz : ∀ a ∈ A, ∫ x, Real.cos (a * x) ∂μ = 0) {R : ℝ} (hR : 0 < R)
    (hAR : ∀ a ∈ A, a ≤ R) : 2 * ∑ a ∈ A, 1 / a ^ 2 ≤ 1 + 32 / R := by
  classical
  have hFd := differentiable_cosT h
  have hb1 : ∀ z, ‖cosT μ z‖ ≤ Real.exp |z.im| := fun z => by simpa using norm_cosT_le h z
  have hb : ∀ z, ‖cosT μ z‖ ≤ Real.exp ‖z‖ := fun z =>
    (hb1 z).trans (Real.exp_le_exp.mpr (Complex.abs_im_le_norm z))
  obtain ⟨n, f, G, hs, hG⟩ := exists_factor hFd cosT_zero hb hR
  have hsd := hs.second_deriv cosT_zero hb hR hG (deriv_cosT_zero h)
  rw [deriv2_cosT_zero h] at hsd
  set m := ∫ x, x ^ 2 ∂μ with hm
  have hm1 : m ≤ 1 := second_moment_le_one h
  have hS : ∑ k, ((1 : ℂ) / f k ^ 2).re ≤ m + 32 / R := by
    have h1 := (Complex.re_le_norm _).trans hsd
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.re_sum] at h1
    linarith
  have hbud : ∑ k, |(f k).im| / ‖f k‖ ^ 2 ≤ 1 := by
    have h1 := hs.budget hR hb1 (one_le_norm_cosT_imag h)
    have h2 := (hs.neg cosT_neg).budget hR hb1 (one_le_norm_cosT_imag h)
    simp only [norm_neg, Complex.neg_im] at h2
    have h3 : ∑ k, |(f k).im| / ‖f k‖ ^ 2 =
        ∑ k, max (f k).im 0 / ‖f k‖ ^ 2 + ∑ k, max (-(f k).im) 0 / ‖f k‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← add_div]; congr 1
      rcases le_total 0 (f k).im with h4 | h4
      · rw [abs_of_nonneg h4, max_eq_left h4, max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos h4, max_eq_right h4, max_eq_left (by linarith)]; ring
    linarith
  set t : ℂ → ℝ := fun w => ((1 : ℂ) / w ^ 2).re + (1 - m) * (|w.im| / ‖w‖ ^ 2) with ht
  have hzero : ∀ k, cosT μ (f k) = 0 := by
    intro k
    rw [hs.2.2, Finset.prod_eq_zero (Finset.mem_univ k), zero_mul]
    rw [div_self (hs.2.1 k).1, sub_self]
  have htn : ∀ k, 0 ≤ t (f k) := by
    intro k
    have h1 := one_zero h (hzero k)
    have hn : 0 < ‖f k‖ := norm_pos_iff.mpr (hs.2.1 k).1
    have h2 : (f k).re ^ 2 + (f k).im ^ 2 = ‖f k‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h2] at h1
    simp only [ht, one_div_sq_re]
    have h3 : ((f k).re ^ 2 - (f k).im ^ 2) / ‖f k‖ ^ 4 + (1 - m) * (|(f k).im| / ‖f k‖ ^ 2) =
        ((f k).re ^ 2 - (f k).im ^ 2 + (1 - m) * |(f k).im| * ‖f k‖ ^ 2) / ‖f k‖ ^ 4 := by
      field_simp
    rw [h3]
    exact div_nonneg (by linarith) (by positivity)
  have hreal : ∀ a : ℝ, t a = 1 / a ^ 2 := by
    intro a
    simp only [ht, Complex.ofReal_im, abs_zero, zero_div, mul_zero, add_zero]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have hmem : ∀ w : ℂ, cosT μ w = 0 → ‖w‖ ≤ R → w ∈ Finset.univ.image f := by
    intro w hw hwR
    rw [hs.2.2] at hw
    rcases mul_eq_zero.mp hw with h1 | h1
    · obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp h1
      refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
      have := (div_eq_one_iff_eq (hs.2.1 k).1).mp (sub_eq_zero.mp hk).symm
      exact this.symm
    · exact absurd h1 (hG w hwR)
  set B : Finset ℝ := A ∪ A.image (fun a => -a) with hB
  have hBs : B.image (fun a : ℝ => (a : ℂ)) ⊆ Finset.univ.image f := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    rcases Finset.mem_union.mp ha with ha | ha
    · refine hmem _ (by rw [cosT_ofReal, hz a ha]; simp) ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hA a ha)]; exact hAR a ha
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      refine hmem _ (by rw [Complex.ofReal_neg, cosT_neg, cosT_ofReal, hz b hb]; simp) ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (hA b hb)]; exact hAR b hb
  have hsumB : ∑ w ∈ B.image (fun a : ℝ => (a : ℂ)), t w = 2 * ∑ a ∈ A, 1 / a ^ 2 := by
    rw [Finset.sum_image (fun _ _ _ _ hab => Complex.ofReal_injective hab), hB,
      Finset.sum_union, Finset.sum_image (fun _ _ _ _ hab => neg_injective hab)]
    · simp only [hreal, neg_sq]; ring
    · rw [Finset.disjoint_left]
      intro a ha ha'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha'
      have := hA _ ha; have := hA _ hb; linarith
  have hcomp : ∑ w ∈ Finset.univ.image f, t w ≤ ∑ k, t (f k) := by
    rw [Finset.sum_comp t f]
    refine Finset.sum_le_sum fun w hw => ?_
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
    have hc : 1 ≤ (Finset.univ.filter fun j => f j = f k).card :=
      Finset.card_pos.mpr ⟨k, by simp⟩
    rw [nsmul_eq_mul]
    have : (1 : ℝ) ≤ ((Finset.univ.filter fun j => f j = f k).card : ℝ) := by exact_mod_cast hc
    exact le_mul_of_one_le_left (htn k) this
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := t) hBs (fun w hw _ => by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw; exact htn k)
  rw [hsumB] at hsub
  have htot : ∑ k, t (f k) = ∑ k, ((1 : ℂ) / f k ^ 2).re +
      (1 - m) * ∑ k, |(f k).im| / ‖f k‖ ^ 2 := by
    simp only [ht]; rw [Finset.sum_add_distrib, Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left hbud (sub_nonneg.mpr hm1)
  linarith

theorem unit_bound [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, |x| ≤ 1) (A : Finset ℝ)
    (hA : ∀ a ∈ A, 0 < a) (hz : ∀ a ∈ A, ∫ x, Real.cos (a * x) ∂μ = 0) :
    2 * ∑ a ∈ A, 1 / a ^ 2 ≤ 1 := by
  have hlim : Filter.Tendsto (fun R : ℝ => 1 + 32 / R) Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    (Filter.eventually_all_finset A).mpr fun a _ => Filter.eventually_ge_atTop a] with R hR hAR
  exact unit_bound_aux h A hA hz hR hAR

/-- **Sharp inverse-square inequality.** If the cosine transform of a probability measure on
`[-r,r]` vanishes at every point of `A`, then `∑ a⁻² ≤ r² / 2`. -/
theorem sharp_inverse_square [IsProbabilityMeasure μ] {r : ℝ} (h : ∀ᵐ x ∂μ, |x| ≤ r)
    (A : Finset ℝ) (hA : ∀ a ∈ A, 0 < a) (hz : ∀ a ∈ A, ∫ x, Real.cos (a * x) ∂μ = 0) :
    ∑ a ∈ A, 1 / a ^ 2 ≤ r ^ 2 / 2 := by
  classical
  have hr0 : 0 ≤ r := by
    obtain ⟨x, hx⟩ := h.exists
    exact (abs_nonneg x).trans hx
  rcases hr0.eq_or_lt with hr | hr
  · subst hr
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · have h1 : ∫ x, Real.cos (a * x) ∂μ = 1 := by
        rw [integral_congr_ae (g := fun _ => (1 : ℝ))]
        · simp
        · filter_upwards [h] with x hx
          rw [abs_nonpos_iff.mp hx]; simp
      rw [hz a ha] at h1; norm_num at h1
  have hme : Measurable fun x : ℝ => x / r := by fun_prop
  have : IsProbabilityMeasure (μ.map fun x => x / r) :=
    (Measure.isProbabilityMeasure_map_iff hme.aemeasurable).mpr inferInstance
  have h1 : ∀ᵐ x ∂(μ.map fun x => x / r), |x| ≤ 1 := by
    rw [ae_map_iff hme.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))]
    filter_upwards [h] with x hx
    rw [abs_div, abs_of_pos hr]; exact (div_le_one hr).mpr hx
  have h2 := unit_bound h1 (A.image fun a => r * a)
    (by simp only [Finset.mem_image]; rintro _ ⟨a, ha, rfl⟩; exact mul_pos hr (hA a ha))
    (by
      simp only [Finset.mem_image]; rintro _ ⟨a, ha, rfl⟩
      rw [integral_map hme.aemeasurable (by fun_prop), ← hz a ha]
      congr 1; ext x; congr 1; field_simp)
  rw [Finset.sum_image (fun _ _ _ _ hab => mul_left_cancel₀ hr.ne' hab)] at h2
  have h3 : ∑ a ∈ A, 1 / (r * a) ^ 2 = (∑ a ∈ A, 1 / a ^ 2) / r ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pow, div_div, mul_comm]
  rw [h3, ← mul_div_assoc, div_le_one (by positivity)] at h2
  linarith

end SteinerbergerSupport
