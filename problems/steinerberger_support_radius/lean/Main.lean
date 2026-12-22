module

public import problems.steinerberger_support_radius.lean.Bound
public import problems.steinerberger_support_radius.lean.Jensen
public import problems.steinerberger_support_radius.lean.Dual

@[expose] public section

open MeasureTheory
namespace SteinerbergerSupport

/-! ### Arbitrary (possibly infinite) sets of real zeros, and the extremal measure -/

/-- The inequality for an arbitrary set of positive zeros. -/
theorem sharp_inverse_square_set {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℝ}
    (h : ∀ᵐ x ∂μ, |x| ≤ r) (S : Set ℝ) (hS : ∀ a ∈ S, 0 < a)
    (hz : ∀ a ∈ S, ∫ x, Real.cos (a * x) ∂μ = 0) :
    Summable (fun a : S => 1 / (a : ℝ) ^ 2) ∧ ∑' a : S, 1 / (a : ℝ) ^ 2 ≤ r ^ 2 / 2 := by
  classical
  have key : ∀ s : Finset S, ∑ a ∈ s, 1 / (a : ℝ) ^ 2 ≤ r ^ 2 / 2 := by
    intro s
    have := sharp_inverse_square h (s.image Subtype.val)
      (by simp only [Finset.mem_image]; rintro _ ⟨a, _, rfl⟩; exact hS _ a.2)
      (by simp only [Finset.mem_image]; rintro _ ⟨a, _, rfl⟩; exact hz _ a.2)
    rwa [Finset.sum_image (fun _ _ _ _ hab => Subtype.ext hab)] at this
  exact ⟨summable_of_sum_le (fun _ => by positivity) key,
    Real.tsum_le_of_sum_le (fun _ => by positivity) key⟩

theorem hasSum_odd_inv_sq : HasSum (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 8) := by
  have h := hasSum_zeta_two
  have he : HasSum (fun k : ℕ => 1 / ((2 * k : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 / 4) := by
    convert h.div_const 4 using 1
    ext k; push_cast; rw [mul_pow, div_div]; ring_nf
  have ho : Summable (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    h.summable.comp_injective (i := fun k : ℕ => 2 * k + 1) (fun a b hab => by simpa using hab)
  have h2 := he.even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) ho.hasSum
  have h3 := h2.unique h
  have h4 : ∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 8 := by linarith
  have h5 := ho.hasSum
  rw [h4] at h5
  simpa using h5

/-- The symmetric two-point measure `(δ_r + δ_{-r}) / 2`. -/
noncomputable def twoPoint (r : ℝ) : Measure ℝ :=
  (2⁻¹ : ENNReal) • Measure.dirac r + (2⁻¹ : ENNReal) • Measure.dirac (-r)

/-- The symmetric two-point probability measure attains equality, with the frequencies
`(2k+1)π/(2r)`, `k ≥ 0`. -/
theorem equality_two_point {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (twoPoint r) ∧ (∀ᵐ x ∂(twoPoint r), |x| ≤ r) ∧
      (∀ k : ℕ, ∫ x, Real.cos ((2 * k + 1) * Real.pi / (2 * r) * x) ∂(twoPoint r) = 0) ∧
      HasSum (fun k : ℕ => 1 / ((2 * k + 1) * Real.pi / (2 * r)) ^ 2) (r ^ 2 / 2) := by
  have hcos : ∀ k : ℕ, Real.cos ((2 * k + 1) * Real.pi / (2 * r) * r) = 0 := by
    intro k
    rw [Real.cos_eq_zero_iff]
    exact ⟨k, by push_cast; field_simp⟩
  unfold twoPoint
  refine ⟨⟨?_⟩, ?_, ?_, ?_⟩
  · simp [ENNReal.inv_two_add_inv_two]
  · have hm : MeasurableSet {x : ℝ | |x| ≤ r} := measurableSet_le (by fun_prop) (by fun_prop)
    rw [ae_add_measure_iff]
    constructor <;> refine Measure.ae_smul_measure ?_ _ <;> rw [ae_dirac_iff hm]
    · exact (abs_of_pos hr).le
    · rw [abs_neg]; exact (abs_of_pos hr).le
  · intro k
    have hi : ∀ y : ℝ, Integrable (fun x : ℝ => Real.cos ((2 * k + 1) * Real.pi / (2 * r) * x))
        ((2⁻¹ : ENNReal) • Measure.dirac y) := fun y =>
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [integral_add_measure (hi _) (hi _), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, mul_neg, Real.cos_neg, hcos k]
    simp
  · have h := hasSum_odd_inv_sq.mul_right (4 * r ^ 2 / Real.pi ^ 2)
    convert h using 1
    · ext k; have := Real.pi_ne_zero; field_simp; norm_num
    · have := Real.pi_ne_zero; field_simp; norm_num

/-! ### Steinerberger's formulation -/

/-- A nonnegative integrable function of positive mass, supported in `[-r,r]`, whose Fourier
coefficients at all `a ∈ A` vanish satisfies `∑ a⁻² ≤ 2 π² r²`. -/
theorem steinerberger_bound {g : ℝ → ℝ} {r : ℝ} (hg : Integrable g) (h0 : ∀ x, 0 ≤ g x)
    (hpos : 0 < ∫ x, g x) (hsupp : ∀ x, r < |x| → g x = 0) (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a)
    (hz : ∀ a ∈ A, ∫ x, (g x : ℂ) * Complex.exp (-(2 * Real.pi * a * x : ℝ) * Complex.I) = 0) :
    ∑ a ∈ A, 1 / (a : ℝ) ^ 2 ≤ 2 * Real.pi ^ 2 * r ^ 2 := by
  classical
  set M := ∫ x, g x with hM
  set ν : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (g x / M) with hν
  have hgM : Integrable fun x => g x / M := hg.div_const M
  have hgM0 : ∀ x, 0 ≤ g x / M := fun x => div_nonneg (h0 x) hpos.le
  have hprob : IsProbabilityMeasure ν := by
    constructor
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgM (.of_forall hgM0), integral_div, div_self hpos.ne']
    simp
  have hae : AEMeasurable (fun x => ENNReal.ofReal (g x / M)) volume :=
    hgM.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hint : ∀ φ : ℝ → ℝ, ∫ x, φ x ∂ν = ∫ x, g x / M * φ x := by
    intro φ
    rw [hν, integral_withDensity_eq_integral_toReal_smul₀ hae (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    congr 1; ext x; rw [ENNReal.toReal_ofReal (hgM0 x), smul_eq_mul]
  have hs : ∀ᵐ x ∂ν, |x| ≤ r := by
    rw [hν, ae_withDensity_iff' hae]
    refine .of_forall fun x hx => ?_
    by_contra! hcon
    exact hx (by simp [hsupp x hcon])
  have hcos : ∀ a ∈ A, ∫ x, Real.cos (2 * Real.pi * a * x) ∂ν = 0 := by
    intro a ha
    have hi : Integrable fun x : ℝ =>
        (g x : ℂ) * Complex.exp (-(2 * Real.pi * a * x : ℝ) * Complex.I) := by
      refine hg.ofReal.mul_bdd (c := 1) (by fun_prop) (.of_forall fun x => ?_)
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    have h1 := integral_re hi
    simp only [RCLike.re_to_complex] at h1
    rw [hz a ha, Complex.zero_re] at h1
    have h2 : ∀ x : ℝ, ((g x : ℂ) * Complex.exp (-(2 * Real.pi * a * x : ℝ) * Complex.I)).re =
        g x * Real.cos (2 * Real.pi * a * x) := by
      intro x
      rw [Complex.re_ofReal_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    simp_rw [h2] at h1
    rw [hint]
    have h3 : ∀ x, g x / M * Real.cos (2 * Real.pi * a * x) =
        (g x * Real.cos (2 * Real.pi * a * x)) / M := fun x => by ring
    simp_rw [h3]
    rw [integral_div, h1, zero_div]
  have hp := Real.pi_pos
  have hinj : Set.InjOn (fun a : ℕ => 2 * Real.pi * (a : ℝ)) A := by
    intro a _ b _ hab
    exact_mod_cast mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) hab
  have key := sharp_inverse_square hs (A.image fun a : ℕ => 2 * Real.pi * (a : ℝ))
    (by
      simp only [Finset.mem_image]; rintro _ ⟨a, ha, rfl⟩
      have : (0 : ℝ) < a := by exact_mod_cast hA a ha
      positivity)
    (by simp only [Finset.mem_image]; rintro _ ⟨a, ha, rfl⟩; exact hcos a ha)
  rw [Finset.sum_image hinj] at key
  have h4 : ∑ a ∈ A, 1 / (2 * Real.pi * (a : ℝ)) ^ 2 =
      (∑ a ∈ A, 1 / (a : ℝ) ^ 2) / (4 * Real.pi ^ 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [div_div]; congr 1; ring
  rw [h4, div_le_iff₀ (by positivity)] at key
  linarith

/-! ### Trigonometric polynomials -/

/-- A cosine polynomial with frequencies in `A` that is positive on `[-R,R]` exists as soon as
`R² < 2 ∑ a⁻²`. -/
theorem exists_pos_of_inverse_square (A : Finset ℝ) (hA : ∀ a ∈ A, 0 < a) {R : ℝ}
    (hR : R ^ 2 < 2 * ∑ a ∈ A, 1 / a ^ 2) :
    ∃ c : ℝ → ℝ, ∀ x, |x| ≤ R → 0 < ∑ a ∈ A, c a * Real.cos (a * x) := by
  refine exists_pos_cos_poly A fun μ _ hμ => ?_
  by_contra! hcon
  have := sharp_inverse_square hμ A hA hcon
  linarith

/-- Density criterion: `R T < π ∑ log (T/a)` suffices, for any `T` bounding `A`. -/
theorem exists_pos_of_density (A : Finset ℝ) {R T : ℝ} (hR : 0 ≤ R) (hT : 0 < T)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ T) (h : R * T < Real.pi * ∑ a ∈ A, Real.log (T / a)) :
    ∃ c : ℝ → ℝ, ∀ x, |x| ≤ R → 0 < ∑ a ∈ A, c a * Real.cos (a * x) := by
  refine exists_pos_cos_poly A fun μ _ hμ => ?_
  by_contra! hcon
  have hz : ∀ a ∈ A, cosT μ a = 0 := fun a ha => by rw [cosT_ofReal, hcon a ha]; simp
  have := jensen_bound (differentiable_cosT hμ) cosT_zero hR hT (norm_cosT_le hμ) A hA
    (fun a ha => ⟨hz a ha, by rw [cosT_neg]; exact hz a ha⟩)
  linarith

/-- **Kozma–Oravecz, Question 2, lower bound.** With frequencies `n²`, `N ≤ n ≤ N+K`, some cosine
polynomial is positive on an interval of length `(min N K + 1) / (4 e N²)`. -/
theorem squares_lower (N K : ℕ) (hN : 1 ≤ N) :
    ∃ c : ℕ → ℝ, ∀ x : ℝ, |x| ≤ ((min N K : ℕ) + 1) / (4 * Real.exp 1 * (N : ℝ) ^ 2) / 2 →
      0 < ∑ n ∈ Finset.Icc N (N + K), c n * Real.cos (2 * Real.pi * (n : ℝ) ^ 2 * x) := by
  classical
  have hp := Real.pi_pos
  have he := Real.exp_pos 1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set m := min N K with hm
  set S := Finset.Icc N (N + m) with hS
  set φ : ℕ → ℝ := fun n => 2 * Real.pi * (n : ℝ) ^ 2 with hφ
  set T : ℝ := 2 * Real.pi * (4 * Real.exp 1 * (N : ℝ) ^ 2) with hT
  have hT0 : 0 < T := by positivity
  have hinj : Set.InjOn φ S := by
    intro a _ b _ hab
    have h1 : (a : ℝ) ^ 2 = (b : ℝ) ^ 2 := mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hab
    exact_mod_cast (pow_left_inj₀ (Nat.cast_nonneg a) (Nat.cast_nonneg b) two_ne_zero).mp h1
  have hmem : ∀ n ∈ S, (0 : ℝ) < n ∧ (n : ℝ) ≤ 2 * N := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    have h3 : n ≤ 2 * N := by have := min_le_left N K; omega
    exact ⟨by exact_mod_cast (by omega : 0 < n), by exact_mod_cast h3⟩
  have hlog : ∀ n ∈ S, 1 ≤ Real.log (T / φ n) := by
    intro n hn
    obtain ⟨h1, h2⟩ := hmem n hn
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
    have : (n : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by nlinarith
    calc Real.exp 1 * φ n = 2 * Real.pi * Real.exp 1 * (n : ℝ) ^ 2 := by simp only [hφ]; ring
      _ ≤ 2 * Real.pi * Real.exp 1 * (4 * (N : ℝ) ^ 2) := by gcongr
      _ = T := by rw [hT]; ring
  have hlogN : 1 < Real.log (T / φ N) := by
    rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ (by positivity)]
    have : 0 < 2 * Real.pi * Real.exp 1 * (N : ℝ) ^ 2 := by positivity
    simp only [hφ, hT]; nlinarith
  have hsum : ((m : ℕ) + 1 : ℝ) < ∑ n ∈ S, Real.log (T / φ n) := by
    have h1 : ((m : ℕ) + 1 : ℝ) = ∑ _n ∈ S, (1 : ℝ) := by
      rw [Finset.sum_const, hS, Nat.card_Icc, nsmul_eq_mul, mul_one,
        show N + m + 1 - N = m + 1 by omega]
      push_cast; ring
    rw [h1]
    exact Finset.sum_lt_sum hlog ⟨N, by simp [hS], hlogN⟩
  obtain ⟨c, hc⟩ := exists_pos_of_density (S.image φ)
    (R := ((m : ℕ) + 1) / (4 * Real.exp 1 * (N : ℝ) ^ 2) / 2) (T := T) (by positivity) hT0
    (by
      simp only [Finset.mem_image]; rintro _ ⟨n, hn, rfl⟩
      obtain ⟨h1, h2⟩ := hmem n hn
      refine ⟨by positivity, ?_⟩
      have h3 := hlog n hn
      by_contra! h4
      have h5 : T / φ n ≤ 1 := (div_le_one (by positivity)).mpr h4.le
      have h6 := Real.log_nonpos (by positivity) h5
      linarith)
    (by
      rw [Finset.sum_image hinj]
      have h1 : ((m : ℕ) + 1 : ℝ) / (4 * Real.exp 1 * (N : ℝ) ^ 2) / 2 * T =
          Real.pi * ((m : ℕ) + 1) := by
        rw [hT]; field_simp
      rw [h1]; exact mul_lt_mul_of_pos_left hsum hp)
  have hsub : S ⊆ Finset.Icc N (N + K) := by
    refine Finset.Icc_subset_Icc le_rfl ?_
    have := min_le_right N K; omega
  refine ⟨fun n => if n ∈ S then c (φ n) else 0, fun x hx => ?_⟩
  have h1 := hc x hx
  rw [Finset.sum_image hinj] at h1
  rw [← Finset.sum_subset hsub (fun n _ hn => by simp [hn])]
  refine h1.trans_eq (Finset.sum_congr rfl fun n hn => ?_)
  simp [hn, hφ]

/-- **Kozma–Oravecz, Question 2, upper bound.** Every real trigonometric polynomial with these
frequencies has a zero in every closed interval of length `(min N K + 1) / (2 N²)`. -/
theorem squares_upper (N K : ℕ) (hN : 1 ≤ N) (c d : ℕ → ℝ) (u : ℝ) :
    ∃ x ∈ Set.Icc u (u + ((min N K : ℕ) + 1) / (2 * (N : ℝ) ^ 2)),
      ∑ n ∈ Finset.Icc N (N + K), (c n * Real.cos (2 * Real.pi * (n : ℝ) ^ 2 * x) +
        d n * Real.sin (2 * Real.pi * (n : ℝ) ^ 2 * x)) = 0 := by
  classical
  have hp := Real.pi_pos
  set φ : ℕ → ℝ := fun n => 2 * Real.pi * (n : ℝ) ^ 2 with hφ
  have hinj : Function.Injective φ := by
    intro a b hab
    have h1 : (a : ℝ) ^ 2 = (b : ℝ) ^ 2 := mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hab
    exact_mod_cast (pow_left_inj₀ (Nat.cast_nonneg a) (Nat.cast_nonneg b) two_ne_zero).mp h1
  obtain ⟨x, hx, hzero⟩ := exists_zero_of_length ((Finset.Icc N (N + K)).image φ)
    (by
      simp only [Finset.mem_image]; rintro _ ⟨n, hn, rfl⟩
      have : (0 : ℝ) < n := by exact_mod_cast hN.trans (Finset.mem_Icc.mp hn).1
      positivity)
    (fun a => c (Function.invFun φ a)) (fun a => d (Function.invFun φ a)) u
  rw [Finset.sum_image hinj.injOn] at hx hzero
  simp only [Function.leftInverse_invFun hinj _] at hzero
  refine ⟨x, ⟨hx.1, hx.2.trans ?_⟩, hzero⟩
  have h1 : ∑ n ∈ Finset.Icc N (N + K), Real.pi / φ n =
      (∑ n ∈ Finset.Icc N (N + K), (1 : ℝ) / (n : ℝ) ^ 2) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hφ]
    rw [mul_assoc, div_div, mul_comm 2 (Real.pi * _), mul_assoc, ← div_div, div_self hp.ne']
  have h2 := sum_inv_sq_le N K hN
  rw [h1]
  have h3 : (((min N K : ℕ) : ℝ) + 1) / (2 * (N : ℝ) ^ 2) =
      ((min N K : ℕ) + 1) / (N : ℝ) ^ 2 / 2 := by rw [div_div]; ring_nf
  rw [h3]; gcongr

/-! ### Optimality of the constant among functions -/

/-- For every `r > 1/4` some nonnegative integrable function of positive mass supported in `[-r,r]`
has vanishing Fourier coefficients at every odd integer. -/
theorem odd_admissible {r : ℝ} (hr : 1 / 4 < r) :
    ∃ g : ℝ → ℝ, Integrable g ∧ (∀ x, 0 ≤ g x) ∧ 0 < ∫ x, g x ∧ (∀ x, r < |x| → g x = 0) ∧
      ∀ k : ℕ, ∫ x, (g x : ℂ) *
        Complex.exp (-(2 * Real.pi * (2 * k + 1 : ℕ) * x : ℝ) * Complex.I) = 0 := by
  set δ := min (r - 1 / 4) (1 / 8) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδr : δ ≤ r - 1 / 4 := min_le_left _ _
  set g₀ : ℝ → ℝ := (Set.Icc (-δ) δ).indicator fun _ => 1 with hg₀
  have hi0 : Integrable g₀ := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (by simp))
  have hn0 : ∀ x, 0 ≤ g₀ x := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hz0 : ∀ x, δ < |x| → g₀ x = 0 := fun x hx =>
    Set.indicator_of_notMem (fun h => absurd (abs_le.mpr h) (not_le.mpr hx)) _
  have hI0 : ∫ x, g₀ x = 2 * δ := by
    rw [hg₀, integral_indicator measurableSet_Icc]
    simp; rw [max_eq_left (by linarith)]; ring
  refine ⟨fun x => g₀ (x - 1 / 4) + g₀ (x + 1 / 4), (hi0.comp_sub_right _).add
    (hi0.comp_add_right _), fun x => add_nonneg (hn0 _) (hn0 _), ?_, ?_, ?_⟩
  · rw [integral_add (hi0.comp_sub_right _) (hi0.comp_add_right _), integral_sub_right_eq_self,
      integral_add_right_eq_self, hI0]
    linarith
  · intro x hx
    have h1 : δ < |x - 1 / 4| := by
      have := abs_sub_abs_le_abs_sub x (1 / 4)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this; linarith
    have h2 : δ < |x + 1 / 4| := by
      have := abs_sub_abs_le_abs_sub x (-(1 / 4))
      rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), sub_neg_eq_add] at this; linarith
    simp only []
    rw [hz0 _ h1, hz0 _ h2, add_zero]
  · intro k
    set E : ℝ → ℂ := fun x => Complex.exp (-(2 * Real.pi * (2 * k + 1 : ℕ) * x : ℝ) * Complex.I)
      with hE
    have hshift : ∀ x, E (x + 1 / 2) = -E x := by
      intro x
      simp only [hE]
      have h1 : -((2 * Real.pi * (2 * k + 1 : ℕ) * (x + 1 / 2) : ℝ) : ℂ) * Complex.I =
          -((2 * Real.pi * (2 * k + 1 : ℕ) * x : ℝ) : ℂ) * Complex.I - Real.pi * Complex.I -
            (k : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [h1, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, Complex.exp_sub_pi_mul_I]
    have hEi : ∀ s : ℝ, Integrable fun x => ((g₀ (x + s) : ℝ) : ℂ) * E x := by
      intro s
      refine (hi0.comp_add_right s).ofReal.mul_bdd (c := 1) (by fun_prop) (.of_forall fun x => ?_)
      simp only [hE]
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    have hsplit : ∀ x, (((g₀ (x - 1 / 4) + g₀ (x + 1 / 4) : ℝ)) : ℂ) * E x =
        ((g₀ (x + -(1 / 4)) : ℝ) : ℂ) * E x + ((g₀ (x + 1 / 4) : ℝ) : ℂ) * E x := by
      intro x; rw [← sub_eq_add_neg]; push_cast; ring
    change ∫ x, (((g₀ (x - 1 / 4) + g₀ (x + 1 / 4) : ℝ)) : ℂ) * E x = 0
    simp_rw [hsplit]
    rw [integral_add (hEi _) (hEi _)]
    have h2 : ∫ x, ((g₀ (x + -(1 / 4)) : ℝ) : ℂ) * E x = -∫ x, ((g₀ (x + 1 / 4) : ℝ) : ℂ) * E x := by
      rw [← integral_add_right_eq_self (μ := volume)
        (fun x => ((g₀ (x + -(1 / 4)) : ℝ) : ℂ) * E x) (1 / 2), ← integral_neg]
      congr 1; ext x
      rw [hshift, show x + 1 / 2 + -(1 / 4) = x + 1 / 4 by ring]; ring
    rw [h2]; ring

/-- The constant `2 π²` in `steinerberger_bound` cannot be lowered, even for finite sets of odd
integers and functions supported in a proper subinterval of the period. -/
theorem steinerberger_constant_optimal {C : ℝ} (hC : C < 2 * Real.pi ^ 2) :
    ∃ (A : Finset ℕ) (g : ℝ → ℝ) (r : ℝ), (∀ a ∈ A, Odd a) ∧ 0 < r ∧ r < 1 / 2 ∧ Integrable g ∧
      (∀ x, 0 ≤ g x) ∧ 0 < ∫ x, g x ∧ (∀ x, r < |x| → g x = 0) ∧
      (∀ a ∈ A, ∫ x, (g x : ℂ) * Complex.exp (-(2 * Real.pi * a * x : ℝ) * Complex.I) = 0) ∧
      C * r ^ 2 < ∑ a ∈ A, 1 / (a : ℝ) ^ 2 := by
  have hlim : Filter.Tendsto (fun r : ℝ => C * r ^ 2) (nhdsWithin (1 / 4) (Set.Ioi (1 / 4)))
      (nhds (C * (1 / 4) ^ 2)) :=
    ((by fun_prop : Continuous fun r : ℝ => C * r ^ 2).tendsto _).mono_left nhdsWithin_le_nhds
  have h1 : C * (1 / 4 : ℝ) ^ 2 < Real.pi ^ 2 / 8 := by linarith
  obtain ⟨r, hrC, hr1, hr2⟩ := ((hlim.eventually_lt_const h1).and
    (Ioo_mem_nhdsGT (by norm_num : (1 / 4 : ℝ) < 1 / 2))).exists
  obtain ⟨s, hs⟩ := (hasSum_odd_inv_sq.eventually_const_lt hrC).exists
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := odd_admissible hr1
  refine ⟨s.image fun k => 2 * k + 1, g, r, ?_, by linarith, hr2, g1, g2, g3, g4, ?_, ?_⟩
  · simp only [Finset.mem_image]; rintro _ ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
  · simp only [Finset.mem_image]; rintro _ ⟨k, _, rfl⟩; exact g5 k
  · rw [Finset.sum_image (fun a _ b _ hab => by simpa using hab)]
    simpa using hs

end SteinerbergerSupport
