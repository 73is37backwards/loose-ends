module

public import problems.hardy_finite_interval.lean.Basic

/-!
# Asymptotics of the passage time near the critical value

As `μ` decreases to the critical value `(κ / p) ^ p`, the passage time `T` blows up like the inverse
square root of the distance to the critical value.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace HardyInterval

private lemma exponent_facts {p : ℝ} (hp : 1 < p) :
    1 < p / (p - 1) ∧ (p - 1) * (p / (p - 1)) = p ∧ (p - 1) * (p / (p - 1) - 1) = 1 ∧
      (p - 1) * (p / (p - 1) - 2) = 2 - p := by
  have h : 0 < p - 1 := by linarith
  refine ⟨by rw [one_lt_div h]; linarith, ?_, ?_, ?_⟩ <;> field_simp <;> ring

private lemma hasDerivAt_P {p : ℝ} (hp : 1 < p) (κ μ s : ℝ) :
    HasDerivAt (P p κ μ) (-κ + p * s ^ (p / (p - 1) - 1)) s := by
  obtain ⟨hq, hpq, -, -⟩ := exponent_facts hp
  have h := (((hasDerivAt_id s).const_mul κ).const_sub μ).add
    ((Real.hasDerivAt_rpow_const (x := s) (p := p / (p - 1)) (Or.inr hq.le)).const_mul (p - 1))
  rw [← mul_assoc, hpq, mul_one] at h
  exact h

private lemma continuous_P {p : ℝ} (hp : 1 < p) (κ μ : ℝ) : Continuous (P p κ μ) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_P hp κ μ s).continuousAt

private lemma P_critical_zero {p κ : ℝ} (hp : 1 < p) (hκ : 0 < κ) :
    P p κ ((κ / p) ^ p) ((κ / p) ^ (p - 1)) = 0 := by
  obtain ⟨-, hpq, -, -⟩ := exponent_facts hp
  have ha : 0 < κ / p := div_pos hκ (by linarith)
  have h1 : (κ / p) ^ p = (κ / p) ^ (p - 1) * (κ / p) := by
    rw [← Real.rpow_add_one ha.ne', sub_add_cancel]
  have h2 : p * (κ / p) = κ := by field_simp
  unfold P
  rw [← Real.rpow_mul ha.le, hpq, h1]
  linear_combination (κ / p) ^ (p - 1) * h2

private lemma deriv_critical_zero {p κ : ℝ} (hp : 1 < p) (hκ : 0 < κ) :
    -κ + p * ((κ / p) ^ (p - 1)) ^ (p / (p - 1) - 1) = 0 := by
  obtain ⟨-, -, h1, -⟩ := exponent_facts hp
  have ha : 0 < κ / p := div_pos hκ (by linarith)
  rw [← Real.rpow_mul ha.le, h1, Real.rpow_one]
  field_simp
  ring

private lemma P_critical_pos {p κ s : ℝ} (hp : 1 < p) (hκ : 0 < κ) (hs : 0 ≤ s)
    (hne : s ≠ (κ / p) ^ (p - 1)) : 0 < P p κ ((κ / p) ^ p) s := by
  obtain ⟨hq, -, -, -⟩ := exponent_facts hp
  set s₀ := (κ / p) ^ (p - 1) with hs₀def
  have hs₀ : 0 < s₀ := Real.rpow_pos_of_pos (div_pos hκ (by linarith)) _
  have hd₀ : -κ + p * s₀ ^ (p / (p - 1) - 1) = 0 := deriv_critical_zero hp hκ
  have h₀ : P p κ ((κ / p) ^ p) s₀ = 0 := P_critical_zero hp hκ
  have hc := continuous_P hp κ ((κ / p) ^ p)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : StrictAntiOn (P p κ ((κ / p) ^ p)) (Icc 0 s₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hasDerivAt_P hp _ _ x).deriv]
      have := Real.rpow_lt_rpow hx.1.le hx.2 (sub_pos.2 hq)
      nlinarith
    have := hanti ⟨hs, hlt.le⟩ ⟨hs₀.le, le_rfl⟩ hlt
    linarith
  · have hmono : StrictMonoOn (P p κ ((κ / p) ^ p)) (Ici s₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn fun x hx => ?_
      rw [interior_Ici] at hx
      rw [(hasDerivAt_P hp _ _ x).deriv]
      have := Real.rpow_lt_rpow hs₀.le hx (sub_pos.2 hq)
      nlinarith
    have := hmono self_mem_Ici (mem_Ici.2 hgt.le) hgt
    linarith

private lemma tendsto_P_div_sq {p κ : ℝ} (hp : 1 < p) (hκ : 0 < κ) :
    Tendsto (fun s => P p κ ((κ / p) ^ p) s / (s - (κ / p) ^ (p - 1)) ^ 2)
      (𝓝[≠] ((κ / p) ^ (p - 1))) (𝓝 (p / (p - 1) * (κ / p) ^ (2 - p) / 2)) := by
  obtain ⟨-, -, -, h2⟩ := exponent_facts hp
  have ha : 0 < κ / p := div_pos hκ (by linarith)
  set s₀ := (κ / p) ^ (p - 1) with hs₀def
  have hs₀ : 0 < s₀ := Real.rpow_pos_of_pos ha _
  have hd₀ : -κ + p * s₀ ^ (p / (p - 1) - 1) = 0 := deriv_critical_zero hp hκ
  have h₀ : P p κ ((κ / p) ^ p) s₀ = 0 := P_critical_zero hp hκ
  have hdd : HasDerivAt (fun s => -κ + p * s ^ (p / (p - 1) - 1))
      (p / (p - 1) * (κ / p) ^ (2 - p)) s₀ := by
    have h := ((Real.hasDerivAt_rpow_const (x := s₀) (p := p / (p - 1) - 1)
      (Or.inl hs₀.ne')).const_mul p).const_add (-κ)
    have e : p * ((p / (p - 1) - 1) * s₀ ^ (p / (p - 1) - 1 - 1))
        = p / (p - 1) * (κ / p) ^ (2 - p) := by
      have e1 : p * (p / (p - 1) - 1) = p / (p - 1) := by
        have : p - 1 ≠ 0 := by linarith
        field_simp
        ring
      have e2 : p / (p - 1) - 1 - 1 = p / (p - 1) - 2 := by ring
      rw [← mul_assoc, e1, e2, hs₀def, ← Real.rpow_mul ha.le, h2]
    rwa [e] at h
  refine HasDerivAt.lhopital_zero_nhdsNE
    (f' := fun s => -κ + p * s ^ (p / (p - 1) - 1)) (g' := fun s => 2 * (s - s₀))
    (Eventually.of_forall fun s => hasDerivAt_P hp _ _ s)
    (Eventually.of_forall fun s => ?_) ?_ ?_ ?_ ?_
  · simpa using ((hasDerivAt_id s).sub_const s₀).fun_pow 2
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_ne_zero two_ne_zero (sub_ne_zero.2 hs)
  · have := (continuous_P hp κ ((κ / p) ^ p)).tendsto s₀
    rw [h₀] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have : Continuous fun s : ℝ => (s - s₀) ^ 2 := by fun_prop
    have := this.tendsto s₀
    rw [sub_self, zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · refine ((hasDerivAt_iff_tendsto_slope.1 hdd).div_const 2).congr fun s => ?_
    rw [slope_def_field, hd₀, sub_zero, div_div, mul_comm (s - s₀)]

private lemma integrableOn_inv_P_far {p κ : ℝ} (hp : 1 < p) (hκ : 0 < κ) :
    IntegrableOn (fun s => (P p κ ((κ / p) ^ p) s)⁻¹)
      (Ioi 0 ∩ {s | 1 < |s - (κ / p) ^ (p - 1)|}) := by
  obtain ⟨hq, -, -, -⟩ := exponent_facts hp
  have hp1 : 0 < p - 1 := by linarith
  have ha : 0 < κ / p := div_pos hκ (by linarith)
  set s₀ := (κ / p) ^ (p - 1) with hs₀def
  set q := p / (p - 1) with hqdef
  have hev : ∀ᶠ s : ℝ in atTop, 2 * κ / (p - 1) ≤ s ^ (q - 1) :=
    (tendsto_rpow_atTop (sub_pos.2 hq)).eventually_ge_atTop _
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop (s₀ + 2)))
  have hs₀ : 0 < s₀ := Real.rpow_pos_of_pos ha _
  have hM0 : 0 < M := by linarith [(hM M le_rfl).2]
  have hbig : IntegrableOn (fun s => (P p κ ((κ / p) ^ p) s)⁻¹) (Ioi M) := by
    have hint : IntegrableOn (fun s : ℝ => 2 / (p - 1) * s ^ (-q)) (Ioi M) :=
      (integrableOn_Ioi_rpow_of_lt (neg_lt_neg hq) hM0).const_mul _
    refine hint.mono' ((continuous_P hp _ _).measurable.inv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hM0.trans hs
    have h1 := (hM s (le_of_lt hs)).1
    rw [div_le_iff₀ hp1] at h1
    have h2 : s ^ q = s ^ (q - 1) * s := by
      rw [← Real.rpow_add_one hs0.ne', sub_add_cancel]
    have h3 : (p - 1) / 2 * s ^ q ≤ P p κ ((κ / p) ^ p) s := by
      have : 0 ≤ (κ / p) ^ p := (Real.rpow_pos_of_pos ha _).le
      unfold P
      rw [← hqdef, h2]
      nlinarith [mul_le_mul_of_nonneg_right h1 hs0.le]
    have h4 : 0 < (p - 1) / 2 * s ^ q := mul_pos (by linarith) (Real.rpow_pos_of_pos hs0 _)
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (h4.trans_le h3)]
    refine (inv_anti₀ h4 h3).trans_eq ?_
    rw [mul_inv, inv_div, Real.rpow_neg hs0.le]
  have hcpt : IntegrableOn (fun s => (P p κ ((κ / p) ^ p) s)⁻¹)
      (Icc 0 M ∩ {s | 1 ≤ |s - s₀|}) := by
    refine ContinuousOn.integrableOn_compact ?_ ?_
    · exact isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
    · refine (continuous_P hp _ _).continuousOn.inv₀ fun s hs => ?_
      refine (P_critical_pos hp hκ hs.1.1 fun h => ?_).ne'
      have : 1 ≤ |s - s₀| := hs.2
      rw [h, ← hs₀def, sub_self, abs_zero] at this
      linarith
  refine (hcpt.union hbig).mono_set fun s hs => ?_
  rcases le_or_gt s M with h | h
  · have h1 : 1 < |s - s₀| := hs.2
    exact Or.inl ⟨⟨le_of_lt hs.1, h⟩, h1.le⟩
  · exact Or.inr h

/-- The passage time blows up like `π √(2 / A) / √ε` at distance `ε` above the critical value. -/
theorem tendsto_sqrt_mul_T {p κ : ℝ} (hp : 1 < p) (hκ : 0 < κ) :
    Tendsto (fun ε => Real.sqrt ε * T p κ ((κ / p) ^ p + ε)) (𝓝[>] 0)
      (𝓝 (Real.pi * Real.sqrt (2 / (p / (p - 1) * (κ / p) ^ (2 - p))))) := by
  have ha : 0 < κ / p := div_pos hκ (by linarith)
  set s₀ := (κ / p) ^ (p - 1) with hs₀def
  set A := p / (p - 1) * (κ / p) ^ (2 - p) with hAdef
  set h := P p κ ((κ / p) ^ p) with hhdef
  have hs₀ : 0 < s₀ := Real.rpow_pos_of_pos ha _
  have hA : 0 < A :=
    mul_pos (div_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos ha _)
  have hcont : Continuous h := continuous_P hp _ _
  have h₀ : h s₀ = 0 := P_critical_zero hp hκ
  have hnonneg : ∀ s, 0 ≤ s → 0 ≤ h s := fun s hs => by
    rcases eq_or_ne s s₀ with e | e
    · rw [e, h₀]
    · exact (P_critical_pos hp hκ hs e).le
  set g := Function.update (fun s => h s / (s - s₀) ^ 2) s₀ (A / 2) with hgdef
  have hg : ∀ s, h s = g s * (s - s₀) ^ 2 := fun s => by
    rcases eq_or_ne s s₀ with e | e
    · rw [e, h₀, sub_self, zero_pow two_ne_zero, mul_zero]
    · rw [hgdef, Function.update_of_ne e, div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.2 e))]
  have hg₀ : g s₀ = A / 2 := Function.update_self ..
  have hgs₀ : ContinuousAt g s₀ := continuousAt_update_same.2 (tendsto_P_div_sq hp hκ)
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s => by
    rcases eq_or_ne s s₀ with e | e
    · rwa [e]
    · rw [hgdef, continuousAt_update_of_ne e]
      exact hcont.continuousAt.div (by fun_prop) (pow_ne_zero 2 (sub_ne_zero.2 e))
  have hgpos : ∀ s, 0 ≤ s → 0 < g s := fun s hs => by
    rcases eq_or_ne s s₀ with e | e
    · rw [e, hg₀]; positivity
    · rw [hgdef, Function.update_of_ne e]
      exact div_pos (P_critical_pos hp hκ hs e) (sq_pos_of_ne_zero (sub_ne_zero.2 e))
  -- the quadratic lower bound near the zero
  obtain ⟨c, hc, hcg⟩ : ∃ c, 0 < c ∧ ∀ s, 0 ≤ s → |s - s₀| ≤ 1 → c ≤ g s := by
    have hK : IsCompact (Icc 0 (s₀ + 1) ∩ {s | |s - s₀| ≤ 1}) :=
      isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)
    have hmem : ∀ s, 0 ≤ s → |s - s₀| ≤ 1 → s ∈ Icc 0 (s₀ + 1) ∩ {s | |s - s₀| ≤ 1} :=
      fun s hs h1 => ⟨⟨hs, by linarith [(abs_le.1 h1).2]⟩, h1⟩
    obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn ⟨s₀, hmem s₀ hs₀.le (by simp)⟩ hgc.continuousOn
    exact ⟨g m, hgpos m hm.1.1, fun s hs h1 => hmin (hmem s hs h1)⟩
  set near := Ioi (0 : ℝ) ∩ {s | |s - s₀| ≤ 1} with hnear
  set far := Ioi (0 : ℝ) ∩ {s | 1 < |s - s₀|} with hfar
  have hnearm : MeasurableSet near :=
    measurableSet_Ioi.inter (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hfarm : MeasurableSet far :=
    measurableSet_Ioi.inter (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hfarint : IntegrableOn (fun s => (h s)⁻¹) far := integrableOn_inv_P_far hp hκ
  have hfarpos : ∀ s ∈ far, 0 < h s := fun s hs => by
    refine P_critical_pos hp hκ (le_of_lt hs.1) fun e => ?_
    have : 1 < |s - s₀| := hs.2
    rw [e, ← hs₀def, sub_self, abs_zero] at this
    linarith
  have hfarle : ∀ ε, 0 < ε → ∀ s ∈ far, (ε + h s)⁻¹ ≤ (h s)⁻¹ := fun ε hε s hs =>
    inv_anti₀ (hfarpos s hs) (by linarith)
  have hmeas : ∀ ε : ℝ, Measurable fun s => (ε + h s)⁻¹ :=
    fun ε => (hcont.measurable.const_add ε).inv
  have hfi : ∀ ε, 0 < ε → IntegrableOn (fun s => (ε + h s)⁻¹) far := fun ε hε => by
    refine hfarint.mono' (hmeas ε).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hfarm] with s hs
    have := hfarpos s hs
    rw [Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
    exact hfarle ε hε s hs
  have hni : ∀ ε, 0 < ε → IntegrableOn (fun s => (ε + h s)⁻¹) near := fun ε hε => by
    have : IntegrableOn (fun s => (ε + h s)⁻¹) (Icc 0 (s₀ + 1)) := by
      refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
      refine (continuous_const.add hcont).continuousOn.inv₀ fun s hs => ?_
      have := hnonneg s hs.1
      exact (show 0 < ε + h s by linarith).ne'
    refine this.mono_set fun s hs => ⟨le_of_lt hs.1, ?_⟩
    have h1 : |s - s₀| ≤ 1 := hs.2
    linarith [(abs_le.1 h1).2]
  have hsplit : ∀ ε, 0 < ε → T p κ ((κ / p) ^ p + ε) =
      (∫ s in near, (ε + h s)⁻¹) + ∫ s in far, (ε + h s)⁻¹ := fun ε hε => by
    have hP : ∀ s, P p κ ((κ / p) ^ p + ε) s = ε + h s := fun s => by
      simp only [hhdef, P]; ring
    have hu : Ioi (0 : ℝ) = near ∪ far := by
      rw [hnear, hfar, ← inter_union_distrib_left]
      refine (inter_eq_left.2 fun s _ => ?_).symm
      exact le_or_gt |s - s₀| 1
    have hd : Disjoint near far :=
      disjoint_left.2 fun s h1 h2 => not_lt_of_ge (α := ℝ) h1.2 h2.2
    unfold T
    simp only [hP]
    rw [hu, setIntegral_union hd hfarm (hni ε hε) (hfi ε hε)]
  -- the far part is negligible
  have hfarlim : Tendsto (fun ε => Real.sqrt ε * ∫ s in far, (ε + h s)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun ε => Real.sqrt ε * ∫ s in far, (h s)⁻¹) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).mul_const (∫ s in far, (h s)⁻¹)
      rw [Real.sqrt_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg hfarm fun s hs => ?_)
      have := hfarpos s hs
      exact inv_nonneg.2 (by linarith)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_on (hfi ε hε) hfarint hfarm (hfarle ε hε)) (Real.sqrt_nonneg _)
  -- the near part, after the substitution `s = s₀ + √ε u`
  set G : ℝ → ℝ → ℝ := fun ε u =>
    near.indicator (fun s => ε * (ε + h s)⁻¹) (s₀ + Real.sqrt ε * u) with hG
  have hsubst : ∀ ε, 0 < ε → Real.sqrt ε * ∫ s in near, (ε + h s)⁻¹ = ∫ u, G ε u := by
    intro ε hε
    have hr : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
    set F := near.indicator (fun s => (ε + h s)⁻¹) with hF
    have h1 : ∫ u, F (s₀ + Real.sqrt ε * u) = (Real.sqrt ε)⁻¹ * ∫ s, F s := by
      rw [Measure.integral_comp_mul_left (fun x => F (s₀ + x)), integral_add_left_eq_self F,
        abs_of_pos (inv_pos.2 hr), smul_eq_mul]
    have h2 : ∀ u, G ε u = ε * F (s₀ + Real.sqrt ε * u) := fun u => by
      simp only [hG, hF, indicator_const_mul]
    simp only [h2]
    rw [integral_const_mul, h1, hF, integral_indicator hnearm, ← mul_assoc]
    congr 1
    rw [← div_eq_mul_inv, Real.div_sqrt]
  have hnearlim : Tendsto (fun ε => ∫ u, G ε u) (𝓝[>] 0) (𝓝 (∫ u, (1 + A / 2 * u ^ 2)⁻¹)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => (1 + c * u ^ 2)⁻¹)
      (Eventually.of_forall fun ε => ?_) ?_ ?_ (Eventually.of_forall fun u => ?_)
    · exact ((((hmeas ε).const_mul ε).indicator hnearm).comp
        (by fun_prop : Measurable fun u => s₀ + Real.sqrt ε * u)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine Eventually.of_forall fun u => ?_
      have hb : 0 < 1 + c * u ^ 2 := by positivity
      simp only [hG]
      by_cases hm : s₀ + Real.sqrt ε * u ∈ near
      · rw [indicator_of_mem hm]
        set s := s₀ + Real.sqrt ε * u with hs
        have hs0 : 0 ≤ s := le_of_lt hm.1
        have hsq : (s - s₀) ^ 2 = ε * u ^ 2 := by
          rw [hs, add_sub_cancel_left, mul_pow, Real.sq_sqrt hε.le]
        have hlow : c * (ε * u ^ 2) ≤ h s := by
          rw [hg s, hsq]
          exact mul_le_mul_of_nonneg_right (hcg s hs0 hm.2) (by positivity)
        have hden : 0 < ε + h s := by linarith [hnonneg s hs0]
        rw [Real.norm_of_nonneg (mul_nonneg hε.le (inv_nonneg.2 hden.le)), ← div_eq_mul_inv,
          inv_eq_one_div, div_le_div_iff₀ hden hb]
        nlinarith
      · rw [indicator_of_notMem hm, norm_zero]
        exact inv_nonneg.2 hb.le
    · have := integrable_inv_one_add_sq.comp_mul_left' (Real.sqrt_pos.2 hc).ne'
      simpa only [mul_pow, Real.sq_sqrt hc.le] using this
    · have hs : Tendsto (fun ε => s₀ + Real.sqrt ε * u) (𝓝[>] 0) (𝓝 s₀) := by
        have : Continuous fun ε => s₀ + Real.sqrt ε * u := by fun_prop
        have := this.tendsto 0
        rw [Real.sqrt_zero, zero_mul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have hlim : Tendsto (fun ε => (1 + g (s₀ + Real.sqrt ε * u) * u ^ 2)⁻¹) (𝓝[>] 0)
          (𝓝 (1 + A / 2 * u ^ 2)⁻¹) := by
        have := (hgs₀.tendsto.comp hs)
        rw [hg₀] at this
        exact ((this.mul_const _).const_add 1).inv₀ (by positivity)
      refine hlim.congr' ?_
      have h1 : ∀ᶠ x in 𝓝 s₀, x ∈ near := by
        have h2 : ∀ᶠ x in 𝓝 s₀, |x - s₀| < 1 := by
          have : Continuous fun x => |x - s₀| := by fun_prop
          exact this.continuousAt.eventually_lt_const (by simp)
        filter_upwards [Ioi_mem_nhds hs₀, h2] with x hx hx'
        exact ⟨hx, le_of_lt hx'⟩
      filter_upwards [self_mem_nhdsWithin, hs.eventually h1] with ε (hε : 0 < ε) hm
      simp only [hG]
      rw [indicator_of_mem hm, hg, add_sub_cancel_left, mul_pow, Real.sq_sqrt hε.le,
        show ε + g (s₀ + Real.sqrt ε * u) * (ε * u ^ 2)
          = ε * (1 + g (s₀ + Real.sqrt ε * u) * u ^ 2) by ring,
        mul_inv, mul_inv_cancel_left₀ hε.ne']
  have hval : ∫ u : ℝ, (1 + A / 2 * u ^ 2)⁻¹ = Real.pi * Real.sqrt (2 / A) := by
    have hA2 : 0 < A / 2 := by positivity
    have h1 := Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) (Real.sqrt (A / 2))
    simp only [mul_pow, Real.sq_sqrt hA2.le] at h1
    rw [h1, integral_univ_inv_one_add_sq, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 hA2)),
      smul_eq_mul, ← Real.sqrt_inv, inv_div, mul_comm]
  have := hnearlim.add hfarlim
  rw [add_zero, hval] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [hsplit ε hε, mul_add, hsubst ε hε]

end HardyInterval
