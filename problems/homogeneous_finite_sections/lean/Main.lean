module

public import problems.homogeneous_finite_sections.lean.Upper
public import problems.homogeneous_finite_sections.lean.Lower
public import problems.homogeneous_finite_sections.lean.Homogeneous
public import problems.homogeneous_finite_sections.lean.Discrete

/-!
# The second term for finite sections of homogeneous kernels

`tendsto_opNorm` is the coefficient conjectured by Bolmarcich for integral operators, and
`tendsto_sectionNorm` the one for finite sums with a decreasing kernel.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HomogeneousSections

variable {p q : ℝ} {k : ℝ → ℝ} {K : ℝ → ℝ → ℝ}

/-- **Convolution form.** For `k ≥ 0` with finite second moment the norm of convolution with `k` on
`L_p(0, L)` is `mass k - (2 π² / (p q)) spread k / L² + o(L⁻²)`. -/
theorem tendsto_convNorm (hpq : p.HolderConjugate q) (hkm : Measurable k) (hk0 : ∀ u, 0 ≤ k u)
    (hk : Integrable k) (hk2 : Integrable fun u => u ^ 2 * k u) (hM : 0 < mass k) :
    Tendsto (fun L => L ^ 2 * (mass k - (convNorm p k L).toReal)) atTop
      (𝓝 (2 * Real.pi ^ 2 / (p * q) * spread k)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε2 : 0 < ε / 2 := by positivity
  set c := 2 * Real.pi ^ 2 / (p * q) * spread k with hc
  have hpos : ∀ d : ℝ, ∀ᶠ L : ℝ in atTop, 0 ≤ mass k - d / L ^ 2 := fun d => by
    have h : Tendsto (fun L : ℝ => mass k - d / L ^ 2) atTop (𝓝 (mass k - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
    rw [sub_zero] at h
    filter_upwards [h.eventually (lt_mem_nhds hM)] with L hL using hL.le
  filter_upwards [eventually_convNorm_le hpq hkm hk0 hk hk2 hM hε2,
    eventually_le_convNorm hpq hkm hk0 hk hk2 hM hε2, hpos (c - ε / 2), hpos (c + ε / 2),
    eventually_gt_atTop 0] with L h1 h2 h3 h4 hL
  have h5 : (convNorm p k L).toReal ≤ mass k - (c - ε / 2) / L ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal h3 h1
  have h6 : mass k - (c + ε / 2) / L ^ 2 ≤ (convNorm p k L).toReal := by
    rw [← ENNReal.toReal_ofReal h4]
    exact ENNReal.toReal_mono (h1.trans_lt ENNReal.ofReal_lt_top).ne h2
  have hL2 : 0 < L ^ 2 := by positivity
  have h7 : c - ε / 2 ≤ L ^ 2 * (mass k - (convNorm p k L).toReal) := by
    rw [← div_le_iff₀' hL2]
    linarith
  have h8 : L ^ 2 * (mass k - (convNorm p k L).toReal) ≤ c + ε / 2 := by
    rw [← le_div_iff₀' hL2]
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The logarithmic moments `∫₀^∞ K(1, t) t^(-1/p) (log t)^j dt`. -/
noncomputable def logMoment (p : ℝ) (K : ℝ → ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.log t ^ j * (K 1 t * t ^ (-1 / p))

/-- The conjectured coefficient `(2 π² / (p q)) (γ - δ² / M)`. -/
noncomputable def coefficient (p q : ℝ) (K : ℝ → ℝ → ℝ) : ℝ :=
  2 * Real.pi ^ 2 / (p * q) * (logMoment p K 2 - logMoment p K 1 ^ 2 / logMoment p K 0)

lemma mass_logKernel (hpq : p.HolderConjugate q) :
    mass (logKernel q K) = logMoment p K 0 := by
  have := integral_logKernel (K := K) hpq 0
  simpa [mass, logMoment] using this

lemma spread_logKernel (hpq : p.HolderConjugate q) :
    spread (logKernel q K) =
      logMoment p K 2 - logMoment p K 1 ^ 2 / logMoment p K 0 := by
  have h1 := integral_logKernel (K := K) hpq 1
  have h2 := integral_logKernel (K := K) hpq 2
  have h1' : ∫ u, u * logKernel q K u = -logMoment p K 1 := by
    simpa [logMoment] using h1
  have h2' : ∫ u, u ^ 2 * logKernel q K u = logMoment p K 2 := by
    simpa [logMoment] using h2
  rw [spread, mass_logKernel hpq, h1', h2', neg_sq]

/-- The norms of the convolution operators attached to `K`. -/
lemma tendsto_convNorm_logKernel (hpq : p.HolderConjugate q)
    (hK : Measurable (Function.uncurry K)) (hK0 : ∀ x y, 0 < x → 0 < y → 0 ≤ K x y)
    (h0 : IntegrableOn (fun t => K 1 t * t ^ (-1 / p)) (Ioi 0))
    (h2 : IntegrableOn (fun t => Real.log t ^ 2 * (K 1 t * t ^ (-1 / p))) (Ioi 0))
    (hM : 0 < logMoment p K 0) :
    Tendsto (fun L => L ^ 2 * (logMoment p K 0 - (convNorm p (logKernel q K) L).toReal)) atTop
      (𝓝 (coefficient p q K)) := by
  have hi0 : Integrable (logKernel q K) := by
    have := (integrable_logKernel_iff (K := K) hpq 0).2 (by simpa using h0)
    simpa using this
  have := tendsto_convNorm hpq (measurable_logKernel hK)
    (fun u => mul_nonneg (hK0 _ _ one_pos (Real.exp_pos _)) (Real.exp_pos _).le) hi0
    ((integrable_logKernel_iff hpq 2).2 h2) (by rwa [mass_logKernel hpq])
  rwa [mass_logKernel hpq, spread_logKernel hpq] at this

/-- **Bolmarcich's conjecture, integral operators.** Let `K ≥ 0` be homogeneous of degree `-1` with
finite logarithmic moments of order `0` and `2`. The norm of the integral operator on `L_p(1, r)` is
`M - (2 π² / (p q)) (γ - δ² / M) / log² r + o(1 / log² r)`. -/
theorem tendsto_opNorm (hpq : p.HolderConjugate q)
    (hK : Measurable (Function.uncurry K)) (hK0 : ∀ x y, 0 < x → 0 < y → 0 ≤ K x y)
    (hom : ∀ t x y, 0 < t → 0 < x → 0 < y → K (t * x) (t * y) = K x y / t)
    (h0 : IntegrableOn (fun t => K 1 t * t ^ (-1 / p)) (Ioi 0))
    (h2 : IntegrableOn (fun t => Real.log t ^ 2 * (K 1 t * t ^ (-1 / p))) (Ioi 0))
    (hM : 0 < logMoment p K 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ a b : ℝ, 0 < a → R ≤ b / a →
      |Real.log (b / a) ^ 2 * (logMoment p K 0 - (opNorm p (Ioo a b) K).toReal) -
        coefficient p q K| < ε := by
  have h := (tendsto_convNorm_logKernel hpq hK hK0 h0 h2 hM).comp Real.tendsto_log_atTop
  have h' := (Metric.tendsto_nhds.1 h ε hε).and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨R, hR⟩ := eventually_atTop.1 h'
  refine ⟨R, fun a b ha hab => ?_⟩
  obtain ⟨h3, h4⟩ := hR _ hab
  rw [opNorm_eq_convNorm hpq hK hom hK0 ha ((one_lt_div ha).1 h4)]
  simpa [Real.dist_eq] using h3

/-- **Bolmarcich's conjecture, finite sums.** If `K` is also decreasing in each variable, the norm
`M_n` of the matrix `(K(i, j))`, `1 ≤ i, j ≤ n`, on `ℓ_p` satisfies
`log² n (M - M_n) → (2 π² / (p q)) (γ - δ² / M)`. -/
theorem tendsto_sectionNorm (hpq : p.HolderConjugate q)
    (hK : Measurable (Function.uncurry K)) (hK0 : ∀ x y, 0 < x → 0 < y → 0 ≤ K x y)
    (hom : ∀ t x y, 0 < t → 0 < x → 0 < y → K (t * x) (t * y) = K x y / t)
    (anti : ∀ x x' y y', 0 < x → x ≤ x' → 0 < y → y ≤ y' → K x' y' ≤ K x y)
    (h0 : IntegrableOn (fun t => K 1 t * t ^ (-1 / p)) (Ioi 0))
    (h2 : IntegrableOn (fun t => Real.log t ^ 2 * (K 1 t * t ^ (-1 / p))) (Ioi 0))
    (hM : 0 < logMoment p K 0) :
    Tendsto (fun n : ℕ => Real.log n ^ 2 * (logMoment p K 0 - (sectionNorm p n K).toReal)) atTop
      (𝓝 (coefficient p q K)) := by
  set M := logMoment p K 0
  set N : ℝ → ℝ := fun L => (convNorm p (logKernel q K) L).toReal with hN
  have hG := tendsto_convNorm_logKernel hpq hK hK0 h0 h2 hM
  have hNlim : Tendsto N atTop (𝓝 M) := by
    have h := hG.mul (tendsto_inv_atTop_zero.pow 2)
    have h' : Tendsto (fun L : ℝ => M - N L) atTop (𝓝 0) := by
      have h3 : coefficient p q K * (0 : ℝ) ^ 2 = 0 := by simp
      rw [h3] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with L hL
      field_simp
      rfl
    simpa using (tendsto_const_nhds (x := M)).sub h'
  -- finiteness of the norms, from the limit being positive
  have hfin : ∀ᶠ L in atTop, convNorm p (logKernel q K) L ≠ ∞ := by
    filter_upwards [hNlim.eventually (lt_mem_nhds hM)] with L hL h
    simp [hN, h] at hL
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- the two lengths
  let L₁ : ℕ → ℝ := fun n => Real.log (((n : ℝ) + 1) / 1)
  let h : ℕ → ℝ := fun n => (Real.log n ^ 3)⁻¹
  let L₂ : ℕ → ℝ := fun n => Real.log (((n : ℝ) + h n) / h n)
  have hge : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n := hlog.eventually_ge_atTop 1
  have hn0 : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0
  have hsmall : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hlog
  have harg : ∀ n : ℕ, 1 ≤ Real.log n →
      ((n : ℝ) + h n) / h n = n * Real.log n ^ 3 + 1 := fun n hn => by
    have h5 : Real.log n ^ 3 ≠ 0 := by positivity
    simp only [h]
    field_simp
  have hr₁ : Tendsto (fun n : ℕ => Real.log n / L₁ n) atTop (𝓝 1) := by
    have h3 : Tendsto (fun n : ℕ => L₁ n / Real.log n) atTop (𝓝 1) := by
      have h4 : Tendsto (fun n : ℕ => 1 + Real.log 2 / Real.log n) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog)
      rw [add_zero] at h4
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ ?_
      · filter_upwards [hge, hn0] with n hn hn1
        rw [one_le_div (by linarith)]
        exact Real.log_le_log hn1 (by simp)
      · filter_upwards [hge, hn0] with n hn hn1
        have h5 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.cast_pos.1 hn1 : 0 < n)
        rw [div_le_iff₀ (by linarith), add_mul, one_mul, div_mul_cancel₀ _ (by linarith),
          ← Real.log_mul hn1.ne' two_ne_zero]
        exact Real.log_le_log (by positivity) (by simp only [div_one]; linarith)
    simpa using h3.inv₀ one_ne_zero
  have hr₂ : Tendsto (fun n : ℕ => Real.log n / L₂ n) atTop (𝓝 1) := by
    have h3 : Tendsto (fun n : ℕ => L₂ n / Real.log n) atTop (𝓝 1) := by
      have h4 : Tendsto (fun n : ℕ => 1 + (Real.log 2 / Real.log n +
          3 * (Real.log (Real.log n) / Real.log n))) atTop (𝓝 (1 + (0 + 3 * 0))) :=
        tendsto_const_nhds.add ((tendsto_const_nhds.div_atTop hlog).add (hsmall.const_mul 3))
      simp only [mul_zero, add_zero] at h4
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ ?_
      · filter_upwards [hge, hn0] with n hn hn1
        have h5 : 1 ≤ Real.log n ^ 3 := one_le_pow₀ hn
        rw [one_le_div (by linarith)]
        refine Real.log_le_log hn1 ?_
        rw [harg n hn]
        nlinarith
      · filter_upwards [hge, hn0] with n hn hn1
        have h5 : 1 ≤ Real.log n ^ 3 := one_le_pow₀ hn
        have h6 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.cast_pos.1 hn1 : 0 < n)
        have hl : 0 < Real.log n := by linarith
        have h7 : L₂ n ≤ Real.log (n * (2 * Real.log n ^ 3)) := by
          refine Real.log_le_log (by positivity) ?_
          rw [harg n hn]
          nlinarith
        rw [Real.log_mul hn1.ne' (by positivity), Real.log_mul two_ne_zero (by positivity),
          Real.log_pow] at h7
        rw [div_le_iff₀ hl]
        refine h7.trans (le_of_eq ?_)
        push_cast
        field_simp
    simpa using h3.inv₀ one_ne_zero
  have hL₁ : Tendsto L₁ atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hlog
    filter_upwards [hn0] with n hn1
    exact Real.log_le_log hn1 (by simp)
  have hL₂ : Tendsto L₂ atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hlog
    filter_upwards [hge, hn0] with n hn hn1
    have h5 : 1 ≤ Real.log n ^ 3 := one_le_pow₀ hn
    refine Real.log_le_log hn1 ?_
    rw [harg n hn]
    nlinarith
  -- the two bounds
  have hup : Tendsto (fun n : ℕ => (Real.log n / L₁ n) ^ 2 * (L₁ n ^ 2 * (M - N (L₁ n)))) atTop
      (𝓝 (coefficient p q K)) := by
    simpa using (hr₁.pow 2).mul (hG.comp hL₁)
  have hlo : Tendsto (fun n : ℕ => (Real.log n / L₂ n) ^ 2 * (L₂ n ^ 2 * (M - N (L₂ n))) -
      (Real.log n)⁻¹ * N (L₂ n)) atTop (𝓝 (coefficient p q K)) := by
    simpa using ((hr₂.pow 2).mul (hG.comp hL₂)).sub
      ((tendsto_inv_atTop_zero.comp hlog).mul (hNlim.comp hL₂))
  have key₂ : ∀ᶠ n : ℕ in atTop, sectionNorm p n K ≠ ∞ ∧
      (sectionNorm p n K).toReal ≤ (1 + h n) * N (L₂ n) := by
    filter_upwards [hge, hn0, hL₂.eventually hfin] with n hn hn1 hf
    have hh : 0 < h n := by simp only [h]; positivity
    have h5 := sectionNorm_le_opNorm (n := n) (K := K) hpq.lt hom anti hh
    rw [opNorm_eq_convNorm hpq hK hom hK0 hh (by linarith)] at h5
    have h6 : ENNReal.ofReal (1 + h n) * convNorm p (logKernel q K) (L₂ n) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
    refine ⟨(h5.trans_lt h6.lt_top).ne, (ENNReal.toReal_mono h6 h5).trans (le_of_eq ?_)⟩
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [hge, hL₂.eventually_gt_atTop 0, key₂] with n hn hL hk
    have hl : 0 < Real.log n := by linarith
    have e1 : (Real.log n / L₂ n) ^ 2 * (L₂ n ^ 2 * (M - N (L₂ n))) =
        Real.log n ^ 2 * (M - N (L₂ n)) := by field_simp
    have e2 : (Real.log n)⁻¹ * N (L₂ n) = Real.log n ^ 2 * (h n * N (L₂ n)) := by
      simp only [h]; field_simp
    rw [e1, e2, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [hk.2]) (by positivity)
  · filter_upwards [hge, hL₁.eventually_gt_atTop 0, key₂, hn0] with n hn hL hk hn1
    have e1 : (Real.log n / L₁ n) ^ 2 * (L₁ n ^ 2 * (M - N (L₁ n))) =
        Real.log n ^ 2 * (M - N (L₁ n)) := by field_simp
    rw [e1]
    have h5 := opNorm_le_sectionNorm (n := n) (K := K) hpq.lt anti
    rw [opNorm_eq_convNorm hpq hK hom hK0 one_pos (by linarith)] at h5
    exact mul_le_mul_of_nonneg_left (by linarith [ENNReal.toReal_mono hk.1 h5]) (by positivity)

end HomogeneousSections
