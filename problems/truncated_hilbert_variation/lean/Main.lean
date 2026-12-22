module

public import problems.truncated_hilbert_variation.lean.Hilbert

/-!
# Total variation does not control the truncated Hilbert transform exponentially

`not_exponential_total_variation` refutes the conjecture of Alaifari, Pierce and Steinerberger, and
`eventually_exists_small_hilbert` gives, for every `p ≥ 1`, functions showing that the exponent in
the corresponding lower bound cannot be smaller than `2 p / (3 p - 2)`.  This is sharp for `p ≤ 2`.
-/

@[expose] public section

open MeasureTheory Set Real Filter
open scoped Interval Topology ENNReal

namespace TruncatedHilbert

/-- The `L^p` norm on a set, as a real number. -/
noncomputable def setLpNorm (p : ℝ) (s : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  (eLpNorm f (ENNReal.ofReal p) (volume.restrict s)).toReal

lemma setLpNorm_eq {p : ℝ} (hp : 0 < p) {s : Set ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (hs : Function.support f ⊆ s) :
    setLpNorm p s f = (∫ y, |f y| ^ p) ^ p⁻¹ := by
  have h0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
  rw [setLpNorm, eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable hs,
    (hf.memLp_of_hasCompactSupport hc).eLpNorm_eq_integral_rpow_norm h0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal]
  · rfl
  · exact rpow_nonneg (integral_nonneg fun y => rpow_nonneg (norm_nonneg _) _) _

variable {a b c d : ℝ}

/-- An interval inside `(a, b)` and away from `(c, d)`. -/
lemma exists_center (h : ¬ Ioo a b ⊆ Ioo c d) :
    ∃ x₀ ρ : ℝ, 0 < ρ ∧ Icc (x₀ - ρ) (x₀ + ρ) ⊆ Ioo a b ∧ ∀ x ∈ Ioo c d, 2 * ρ ≤ |x - x₀| := by
  obtain ⟨z, hz, hzJ⟩ := not_subset.1 h
  obtain ⟨x₀, r, hr, hx₀, hJ⟩ : ∃ x₀ r : ℝ, 0 < r ∧ x₀ ∈ Ioo a b ∧ ∀ x ∈ Ioo c d, r ≤ |x - x₀| := by
    rcases le_or_gt z c with hzc | hzc
    · refine ⟨(a + z) / 2, c - (a + z) / 2, by linarith [hz.1],
        ⟨by linarith [hz.1], by linarith [hz.1, hz.2]⟩, fun x hx => ?_⟩
      exact (by linarith [hx.1] : _ ≤ x - (a + z) / 2).trans (le_abs_self _)
    · have hzd : d ≤ z := not_lt.1 fun hd => hzJ ⟨hzc, hd⟩
      refine ⟨(z + b) / 2, (z + b) / 2 - d, by linarith [hz.2],
        ⟨by linarith [hz.1, hz.2], by linarith [hz.2]⟩, fun x hx => ?_⟩
      exact (by linarith [hx.2] : _ ≤ -(x - (z + b) / 2)).trans (neg_le_abs _)
  have h1 : 0 < x₀ - a := by linarith [hx₀.1]
  have h2 : 0 < b - x₀ := by linarith [hx₀.2]
  set μ := min (min (x₀ - a) (b - x₀)) r
  have hμ : 0 < μ := lt_min (lt_min h1 h2) hr
  have h3 : μ ≤ x₀ - a := (min_le_left _ _).trans (min_le_left _ _)
  have h4 : μ ≤ b - x₀ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨x₀, μ / 2, by positivity, fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩,
    fun x hx => ?_⟩
  linarith [hJ x hx, min_le_right (min (x₀ - a) (b - x₀)) r]

/-- The admissible functions: nonzero, continuously differentiable, compactly supported in
`(a, b)`. -/
structure IsTest (a b : ℝ) (f : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 f
  compact : HasCompactSupport f
  support_subset : tsupport f ⊆ Ioo a b
  norm_pos : 0 < setLpNorm 2 (Ioo a b) f

/-- The family of examples, indexed by `m`. -/
theorem exists_family (h : ¬ Ioo a b ⊆ Ioo c d) {p : ℝ} (hp : 1 ≤ p) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ m : ℕ, ∃ f : ℝ → ℝ, IsTest a b f ∧
      setLpNorm p (Ioo a b) (deriv f) ≤ K * deg m ^ (3 / 2 - 1 / p) * setLpNorm 2 (Ioo a b) f ∧
      eLpNorm (hilbert f) 2 (volume.restrict (Ioo c d)) ≤
        ENNReal.ofReal (C * (1 / 2) ^ (2 * m + 1) * setLpNorm 2 (Ioo a b) f) := by
  obtain ⟨x₀, ρ, hρ, hI, hJ⟩ := exists_center h
  have hp0 : 0 < p := by linarith
  have hπ := pi_pos
  set X := ρ * ρ⁻¹ ^ p * (11 ^ (p - 1) * (22 * π)) with hX
  have hX0 : 0 < X := by positivity
  refine ⟨X ^ p⁻¹ * (40000 / ρ) ^ (2 : ℝ)⁻¹, √(d - c) / √ρ + 1, by positivity, by positivity,
    fun m => ?_⟩
  have hd := deg_pos m
  have hd1 := one_le_deg m
  have hsub := (tsupport_bumpAt_subset (m := m) (x₀ := x₀) hρ).trans hI
  have hcs : HasCompactSupport (bumpAt m x₀ ρ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_bumpAt_subset hρ)
  have hcd := contDiff_bumpAt m x₀ ρ
  set A := ∫ v in (-1)..1, bump m v ^ 2 with hA
  have hAle := le_integral_bump_sq m
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hAle
  -- the `L²` norm
  have hn2 : setLpNorm 2 (Ioo a b) (bumpAt m x₀ ρ) = (ρ * A) ^ (2 : ℝ)⁻¹ := by
    rw [setLpNorm_eq two_pos hcd.continuous hcs ((subset_tsupport _).trans hsub)]
    congr 1
    simp_rw [rpow_two, sq_abs]
    exact integral_rescale (F := fun v => bump m v ^ 2) hρ fun v hv => by simp [bump_eq_zero hv]
  -- the `L^p` norm of the derivative
  have hb' := continuous_bump' m
  have hint : ∫ v in (-1)..1, |bump' m v| ^ p ≤ (11 * deg m) ^ (p - 1) * (22 * π) := by
    calc ∫ v in (-1)..1, |bump' m v| ^ p
        ≤ ∫ v in (-1)..1, (11 * deg m) ^ (p - 1) * |bump' m v| := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            ((hb'.abs.rpow_const fun _ => Or.inr hp0.le).intervalIntegrable _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun v _ => ?_
          rcases (abs_nonneg (bump' m v)).eq_or_lt with h0 | h0
          · rw [← h0, zero_rpow hp0.ne', mul_zero]
          · calc |bump' m v| ^ p = |bump' m v| ^ (p - 1) * |bump' m v| := by
                  rw [← rpow_add_one h0.ne']; ring_nf
              _ ≤ _ := by
                  gcongr
                  exact abs_bump'_le m v
      _ = (11 * deg m) ^ (p - 1) * ∫ v in (-1)..1, |bump' m v| :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by gcongr; exact integral_abs_bump'_le m
  have hnp : setLpNorm p (Ioo a b) (deriv (bumpAt m x₀ ρ)) ≤ X ^ p⁻¹ * deg m ^ (1 - 1 / p) := by
    rw [setLpNorm_eq hp0 (hcd.continuous_deriv le_rfl) hcs.deriv
      ((support_deriv_subset).trans hsub), deriv_bumpAt]
    have e1 : ∫ y, |bump' m ((y - x₀) / ρ) / ρ| ^ p =
        ρ * (ρ⁻¹ ^ p * ∫ v in (-1)..1, |bump' m v| ^ p) := by
      have := integral_rescale (x₀ := x₀) (F := fun v => ρ⁻¹ ^ p * |bump' m v| ^ p) hρ
        fun v hv => by simp [bump'_eq_zero hv, zero_rpow hp0.ne']
      rw [← intervalIntegral.integral_const_mul, ← this]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.2 hρ), mul_comm,
        mul_rpow (inv_nonneg.2 hρ.le) (abs_nonneg _)]
    have hnonneg : 0 ≤ ∫ v in (-1)..1, |bump' m v| ^ p :=
      intervalIntegral.integral_nonneg (by norm_num) fun v _ => rpow_nonneg (abs_nonneg _) _
    rw [e1]
    calc (ρ * (ρ⁻¹ ^ p * ∫ v in (-1)..1, |bump' m v| ^ p)) ^ p⁻¹
        ≤ (ρ * (ρ⁻¹ ^ p * ((11 * deg m) ^ (p - 1) * (22 * π)))) ^ p⁻¹ := by gcongr
      _ = (X * deg m ^ (p - 1)) ^ p⁻¹ := by
          rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 11) hd.le, hX]; ring_nf
      _ = X ^ p⁻¹ * deg m ^ (1 - 1 / p) := by
          rw [mul_rpow hX0.le (by positivity), ← rpow_mul hd.le]
          congr 2; field_simp
  have hpos : 0 < setLpNorm 2 (Ioo a b) (bumpAt m x₀ ρ) := by rw [hn2]; positivity
  refine ⟨bumpAt m x₀ ρ, ⟨hcd, hcs, hsub, hpos⟩, hnp.trans ?_, ?_⟩
  · have h1 : 1 ≤ (40000 / ρ) ^ (2 : ℝ)⁻¹ * deg m ^ (2 : ℝ)⁻¹ * (ρ * A) ^ (2 : ℝ)⁻¹ := by
      rw [← mul_rpow (by positivity) hd.le, ← mul_rpow (by positivity) (by positivity)]
      refine one_le_rpow ?_ (by norm_num)
      calc (1 : ℝ) = 40000 / ρ * deg m * (ρ * (1 / (40000 * deg m))) := by field_simp
        _ ≤ _ := by gcongr
    have h2 : deg m ^ (3 / 2 - 1 / p) = deg m ^ (1 - 1 / p) * deg m ^ (2 : ℝ)⁻¹ := by
      rw [← rpow_add hd]; congr 1; ring
    rw [hn2, h2]
    calc X ^ p⁻¹ * deg m ^ (1 - 1 / p) = X ^ p⁻¹ * deg m ^ (1 - 1 / p) * 1 := (mul_one _).symm
      _ ≤ X ^ p⁻¹ * deg m ^ (1 - 1 / p) *
          ((40000 / ρ) ^ (2 : ℝ)⁻¹ * deg m ^ (2 : ℝ)⁻¹ * (ρ * A) ^ (2 : ℝ)⁻¹) := by gcongr
      _ = _ := by ring
  · have hmeas : AEStronglyMeasurable (hilbert (bumpAt m x₀ ρ)) (volume.restrict (Ioo c d)) := by
      have hj : StronglyMeasurable
          (Function.uncurry fun x y : ℝ => bumpAt m x₀ ρ y / (x - y)) :=
        ((hcd.continuous.measurable.comp measurable_snd).div
          (measurable_fst.sub measurable_snd)).stronglyMeasurable
      refine ((hj.integral_prod_right (ν := volume)).const_mul (1 / π)).aestronglyMeasurable.congr
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx => ?_))
      refine (hilbert_eq_integral fun hx' => ?_).symm
      have h' := tsupport_bumpAt_subset hρ hx'
      have h1 : |x - x₀| ≤ ρ := abs_le.2 ⟨by linarith [h'.1], by linarith [h'.2]⟩
      linarith [hJ x hx]
    have hbound : ∀ᵐ x ∂volume.restrict (Ioo c d),
        ‖hilbert (bumpAt m x₀ ρ) x‖ ≤ (1 / 2) ^ (2 * m + 1) * √A :=
      (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx =>
        abs_hilbert_bumpAt_le hρ (hJ x hx))
    refine (eLpNorm_le_of_ae_bound hmeas hbound).trans ?_
    have h2 : (volume.restrict (Ioo c d) univ) ^ (2 : ℝ≥0∞).toReal⁻¹ = ENNReal.ofReal √(d - c) := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofNat]
      rcases le_total 0 (d - c) with h0 | h0
      · rw [ENNReal.ofReal_rpow_of_nonneg h0 (by norm_num), sqrt_eq_rpow, one_div]
      · rw [ENNReal.ofReal_of_nonpos h0, sqrt_eq_zero_of_nonpos h0, ENNReal.ofReal_zero,
          ENNReal.zero_rpow_of_pos (by norm_num)]
    rw [h2, ← ENNReal.ofReal_mul (sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (ρ * A) ^ (2 : ℝ)⁻¹ = √ρ * √A := by
      rw [← one_div, ← sqrt_eq_rpow, sqrt_mul hρ.le]
    have h4 : 0 < √ρ := sqrt_pos.2 hρ
    rw [hn2, h3]
    calc √(d - c) * ((1 / 2) ^ (2 * m + 1) * √A)
        = √(d - c) / √ρ * (1 / 2) ^ (2 * m + 1) * (√ρ * √A) := by field_simp
      _ ≤ _ := by gcongr; linarith

/-- **Optimality of the exponent.** Let `p ≥ 1` and let `(a, b)` not be contained in `(c, d)`.
For every large `κ` there is a test function on `(a, b)` with `‖f'‖_p ≤ κ ‖f‖₂` whose Hilbert
transform on `(c, d)` has norm at most `C exp (-δ κ ^ (2 p / (3 p - 2))) ‖f‖₂`. -/
theorem eventually_exists_small_hilbert (h : ¬ Ioo a b ⊆ Ioo c d) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ κ in atTop, ∃ f : ℝ → ℝ, IsTest a b f ∧
      setLpNorm p (Ioo a b) (deriv f) ≤ κ * setLpNorm 2 (Ioo a b) f ∧
      eLpNorm (hilbert f) 2 (volume.restrict (Ioo c d)) ≤
        ENNReal.ofReal (C * exp (-δ * κ ^ (2 * p / (3 * p - 2))) * setLpNorm 2 (Ioo a b) f) := by
  obtain ⟨K, C, hK, hC, hfam⟩ := exists_family h hp
  have hp0 : 0 < p := by linarith
  have h3p : 0 < 3 * p - 2 := by linarith
  set γ := 2 * p / (3 * p - 2) with hγ
  have hγ0 : 0 < γ := by positivity
  have hα : (3 / 2 - 1 / p) * γ = 1 := by rw [hγ]; field_simp
  have hα' : 3 / 2 - 1 / p = γ⁻¹ := eq_inv_of_mul_eq_one_left hα
  have hl2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨C * 4, log 2 * K⁻¹ ^ γ, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop K] with κ hκ
  have hκ0 : 0 < κ := hK.trans_le hκ
  set Y := (κ / K) ^ γ with hY
  have hY1 : 1 ≤ Y := one_le_rpow ((one_le_div hK).2 hκ) hγ0.le
  set m := ⌊(Y - 1) / 2⌋₊ with hm
  have hm1 : (m : ℝ) ≤ (Y - 1) / 2 := Nat.floor_le (by linarith)
  have hm2 : (Y - 1) / 2 < m + 1 := Nat.lt_floor_add_one _
  have hd := deg_pos m
  have hdY : deg m ≤ Y := by unfold deg; linarith
  obtain ⟨f, hf, h1, h2⟩ := hfam m
  have hn := hf.norm_pos
  refine ⟨f, hf, h1.trans ?_, h2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · gcongr
    calc K * deg m ^ (3 / 2 - 1 / p) ≤ K * Y ^ (3 / 2 - 1 / p) := by
          gcongr; rw [hα']; positivity
      _ = K * (κ / K) := by rw [hY, hα', rpow_rpow_inv (by positivity) hγ0.ne']
      _ = κ := by field_simp
  · refine mul_le_mul_of_nonneg_right ?_ hn.le
    have e1 : (1 / 2 : ℝ) ^ (2 * m + 1) = exp (-(log 2 * deg m)) := by
      rw [← rpow_natCast, rpow_def_of_pos (by norm_num), one_div, log_inv, deg]
      push_cast; ring_nf
    have e2 : log 2 * K⁻¹ ^ γ * κ ^ γ = log 2 * Y := by
      rw [hY, div_eq_mul_inv, mul_rpow hκ0.le (by positivity)]; ring
    have e3 : (4 : ℝ) = exp (2 * log 2) := by
      rw [two_mul, exp_add, exp_log two_pos]; norm_num
    rw [e1, mul_assoc C, neg_mul, e2, e3, ← exp_add]
    gcongr
    have : Y - 2 ≤ deg m := by unfold deg; linarith
    nlinarith

/-- **The conjecture of Alaifari, Pierce and Steinerberger is false.** If `(a, b)` is not contained
in `(c, d)`, there are no constants `c₁, c₂ > 0` such that
`‖H f‖_{L²(c, d)} ≥ c₁ exp (-c₂ ‖f'‖₁ / ‖f‖₂) ‖f‖₂` for all test functions `f` on `(a, b)`. -/
theorem not_exponential_total_variation (h : ¬ Ioo a b ⊆ Ioo c d) :
    ¬ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ f : ℝ → ℝ, IsTest a b f →
      ENNReal.ofReal (c₁ * exp (-c₂ * (setLpNorm 1 (Ioo a b) (deriv f) / setLpNorm 2 (Ioo a b) f)) *
        setLpNorm 2 (Ioo a b) f) ≤ eLpNorm (hilbert f) 2 (volume.restrict (Ioo c d)) := by
  rintro ⟨c₁, c₂, hc₁, hc₂, H⟩
  obtain ⟨C, δ, hC, hδ, hev⟩ := eventually_exists_small_hilbert h le_rfl
  have hlim : Tendsto (fun κ : ℝ => κ * (δ * κ - c₂)) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _
      (tendsto_id.const_mul_atTop hδ))
  obtain ⟨κ, ⟨f, hf, h1, h2⟩, hκ⟩ :=
    (hev.and (hlim.eventually_gt_atTop (log (C / c₁)))).exists
  have hn := hf.norm_pos
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((H f hf).trans h2)
  have h4 := le_of_mul_le_mul_right h3 hn
  have h5 : setLpNorm 1 (Ioo a b) (deriv f) / setLpNorm 2 (Ioo a b) f ≤ κ := (div_le_iff₀ hn).2 h1
  have h6 : c₁ * exp (-c₂ * κ) ≤ C * exp (-δ * κ ^ (2 : ℝ)) := by
    refine le_trans ?_ (h4.trans (le_of_eq (by norm_num)))
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hc₁.le
    exact mul_le_mul_of_nonpos_left h5 (by linarith)
  have h7 : exp (κ * (δ * κ - c₂)) ≤ C / c₁ := by
    rw [le_div_iff₀ hc₁]
    have e : κ * (δ * κ - c₂) = -c₂ * κ + δ * κ ^ (2 : ℝ) := by rw [rpow_two]; ring
    rw [e, exp_add]
    calc exp (-c₂ * κ) * exp (δ * κ ^ (2 : ℝ)) * c₁
        = c₁ * exp (-c₂ * κ) * exp (δ * κ ^ (2 : ℝ)) := by ring
      _ ≤ C * exp (-δ * κ ^ (2 : ℝ)) * exp (δ * κ ^ (2 : ℝ)) := by gcongr
      _ = C := by rw [mul_assoc, ← exp_add]; simp
  exact absurd ((le_log_iff_exp_le (by positivity)).2 h7) (not_le.2 hκ)

end TruncatedHilbert
