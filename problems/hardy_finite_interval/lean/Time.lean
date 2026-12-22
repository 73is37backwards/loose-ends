module

public import problems.hardy_finite_interval.lean.Basic

/-!
# The passage time

Positivity of `P` above the critical value, and the passage time `T` as a strictly decreasing
function of `μ` taking every positive value exactly once.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace HardyInterval

/-- The critical value of `μ`, above which `P` is positive on `[0, ∞)`. -/
noncomputable def muCrit (p κ : ℝ) : ℝ := (max κ 0 / p) ^ p

private lemma one_lt_q {p : ℝ} (hp : 1 < p) : 1 < p / (p - 1) := by
  rw [one_lt_div (by linarith)]; linarith

private lemma sub_muCrit_le_P {p κ μ s : ℝ} (hp : 1 < p) (hs : 0 ≤ s) :
    μ - muCrit p κ ≤ P p κ μ s := by
  have hp0 : 0 < p := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hsq : 0 ≤ s ^ (p / (p - 1)) := Real.rpow_nonneg hs _
  unfold P muCrit
  rcases le_total κ 0 with hκ | hκ
  · rw [max_eq_right hκ, zero_div, Real.zero_rpow hp0.ne']
    nlinarith [mul_nonneg (neg_nonneg.2 hκ) hs, mul_nonneg (sub_nonneg.2 hp.le) hsq]
  · rw [max_eq_left hκ]
    have hy := Real.young_inequality_of_nonneg (div_nonneg hκ hp0.le) hs
      (Real.HolderConjugate.conjExponent hp)
    rw [Real.conjExponent] at hy
    have := mul_le_mul_of_nonneg_left hy hp0.le
    have e1 : p * (κ / p * s) = κ * s := by field_simp
    have e2 : p * ((κ / p) ^ p / p + s ^ (p / (p - 1)) / (p / (p - 1)))
        = (κ / p) ^ p + (p - 1) * s ^ (p / (p - 1)) := by
      field_simp
    linarith

private lemma P_maximizer {p κ μ : ℝ} (hp : 1 < p) :
    P p κ μ ((max κ 0 / p) ^ (p - 1)) = μ - muCrit p κ := by
  have hp0 : 0 < p := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hm : 0 ≤ max κ 0 / p := div_nonneg (le_max_right _ _) hp0.le
  have hq : ((max κ 0 / p) ^ (p - 1)) ^ (p / (p - 1)) = (max κ 0 / p) ^ p := by
    rw [← Real.rpow_mul hm, mul_div_cancel₀ _ hp1]
  have hk : κ * (max κ 0 / p) ^ (p - 1) = p * (max κ 0 / p) ^ p := by
    rcases le_total κ 0 with hκ | hκ
    · rw [max_eq_right hκ, zero_div, Real.zero_rpow hp0.ne', Real.zero_rpow hp1]
      ring
    · rw [max_eq_left hκ] at hm ⊢
      have : (κ / p) ^ p = (κ / p) ^ (p - 1) * (κ / p) := by
        rw [← Real.rpow_add_one' hm (by simpa using hp0.ne'), sub_add_cancel]
      rw [this]
      field_simp
  unfold P muCrit
  rw [hq, hk]
  ring

/-- `P` is positive on `[0, ∞)` exactly when `μ` exceeds the critical value. -/
theorem P_pos_iff {p : ℝ} (hp : 1 < p) (κ μ : ℝ) :
    (∀ s, 0 ≤ s → 0 < P p κ μ s) ↔ muCrit p κ < μ := by
  constructor
  · intro h
    have := h _ (Real.rpow_nonneg
      (div_nonneg (le_max_right κ 0) (by linarith : (0 : ℝ) ≤ p)) (p - 1))
    rw [P_maximizer hp] at this
    linarith
  · intro h s hs
    linarith [sub_muCrit_le_P (κ := κ) (μ := μ) hp hs]

private lemma continuous_P {p : ℝ} (hp : 1 < p) (κ μ : ℝ) : Continuous (P p κ μ) := by
  have := Real.continuous_rpow_const (q := p / (p - 1)) (by linarith [one_lt_q hp])
  unfold P
  fun_prop

private lemma continuousOn_inv_P {p κ μ : ℝ} (hp : 1 < p) (h : muCrit p κ < μ) :
    ContinuousOn (fun s => (P p κ μ s)⁻¹) (Ici 0) :=
  (continuous_P hp κ μ).continuousOn.inv₀ fun s hs => ((P_pos_iff hp κ μ).2 h s hs).ne'

/-- The reciprocal of `P` is integrable on `(0, ∞)` above the critical value. -/
theorem integrableOn_inv_P {p κ μ : ℝ} (hp : 1 < p) (h : muCrit p κ < μ) :
    IntegrableOn (fun s => (P p κ μ s)⁻¹) (Ioi 0) := by
  have hq := one_lt_q hp
  have hp1 : 0 < p - 1 := by linarith
  obtain ⟨R, hR⟩ := eventually_atTop.1 <|
    ((tendsto_rpow_atTop (sub_pos.2 hq)).eventually_ge_atTop (2 * (|κ| + |μ|) / (p - 1))).and
      (eventually_ge_atTop (1 : ℝ))
  have hR1 : 1 ≤ R := (hR R le_rfl).2
  have hR0 : 0 < R := by linarith
  rw [← Ioc_union_Ioi_eq_Ioi hR0.le]
  refine IntegrableOn.union ?_ ?_
  · exact (((continuousOn_inv_P hp h).mono Icc_subset_Ici_self).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  · refine Integrable.mono' (g := fun s => 2 / (p - 1) * s ^ (-(p / (p - 1))))
      ((integrableOn_Ioi_rpow_of_lt (neg_lt_neg hq) hR0).const_mul _)
      (continuous_P hp κ μ).measurable.inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : R < s := hs
    have hs0 : 0 < s := by linarith
    obtain ⟨h1, h2⟩ := hR s hs'.le
    have hPpos := (P_pos_iff hp κ μ).2 h s hs0.le
    have hsq : 0 < s ^ (p / (p - 1)) := Real.rpow_pos_of_pos hs0 _
    have hlow : (p - 1) / 2 * s ^ (p / (p - 1)) ≤ P p κ μ s := by
      have e : s ^ (p / (p - 1)) = s ^ (p / (p - 1) - 1) * s := by
        rw [← Real.rpow_add_one hs0.ne', sub_add_cancel]
      rw [div_le_iff₀ hp1] at h1
      have h3 := mul_le_mul_of_nonneg_right h1 hs0.le
      have h4 : κ * s ≤ |κ| * s := mul_le_mul_of_nonneg_right (le_abs_self κ) hs0.le
      have h5 : |μ| ≤ |μ| * s := le_mul_of_one_le_right (abs_nonneg μ) h2
      have h6 : -μ ≤ |μ| := neg_le_abs μ
      unfold P
      nlinarith
    rw [Real.norm_of_nonneg (inv_nonneg.2 hPpos.le), Real.rpow_neg hs0.le]
    refine (inv_anti₀ (mul_pos (by linarith) hsq) hlow).trans_eq ?_
    field_simp

/-- The passage time is strictly decreasing above the critical value. -/
theorem T_strictAntiOn {p : ℝ} (hp : 1 < p) (κ : ℝ) :
    StrictAntiOn (T p κ) (Ioi (muCrit p κ)) := by
  intro a ha b hb hab
  have hlt : ∀ s ∈ Ioi (0 : ℝ), (P p κ b s)⁻¹ < (P p κ a s)⁻¹ := fun s hs =>
    inv_strictAnti₀ ((P_pos_iff hp κ a).2 ha s (le_of_lt hs)) (by unfold P; linarith)
  have hia := integrableOn_inv_P hp ha
  have hib := integrableOn_inv_P hp hb
  have hpos : 0 < ∫ s in Ioi (0 : ℝ), ((P p κ a s)⁻¹ - (P p κ b s)⁻¹) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi (0 : ℝ)) fun s hs =>
        ⟨(sub_pos.2 (hlt s hs)).ne', hs⟩)
      simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (sub_pos.2 (hlt s hs)).le
    · exact hia.sub hib
  rw [integral_sub hia hib] at hpos
  exact sub_pos.1 hpos

private lemma norm_inv_P_le {p κ μ₁ μ s : ℝ} (hp : 1 < p) (h : muCrit p κ < μ₁) (hμ : μ₁ ≤ μ)
    (hs : 0 ≤ s) : ‖(P p κ μ s)⁻¹‖ ≤ (P p κ μ₁ s)⁻¹ := by
  have h1 := (P_pos_iff hp κ μ₁).2 h s hs
  have h2 : P p κ μ₁ s ≤ P p κ μ s := by unfold P; linarith
  rw [Real.norm_of_nonneg (inv_nonneg.2 (h1.le.trans h2))]
  exact inv_anti₀ h1 h2

private lemma continuousOn_T {p : ℝ} (hp : 1 < p) (κ : ℝ) :
    ContinuousOn (T p κ) (Ioi (muCrit p κ)) := by
  intro μ₀ hμ₀
  have hμ₀' : muCrit p κ < μ₀ := hμ₀
  obtain ⟨μ₁, h1, h2⟩ := exists_between hμ₀'
  refine (continuousAt_of_dominated (bound := fun s => (P p κ μ₁ s)⁻¹)
    (Eventually.of_forall fun μ => (continuous_P hp κ μ).measurable.inv.aestronglyMeasurable)
    ?_ (integrableOn_inv_P hp h1) ?_).continuousWithinAt
  · filter_upwards [Ioi_mem_nhds h2] with μ hμ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact norm_inv_P_le hp h1 (le_of_lt hμ) (le_of_lt hs)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have := (P_pos_iff hp κ μ₀).2 hμ₀' s (le_of_lt hs)
    refine ContinuousAt.inv₀ ?_ this.ne'
    unfold P
    fun_prop

private lemma tendsto_T_atTop {p : ℝ} (hp : 1 < p) (κ : ℝ) :
    Tendsto (T p κ) atTop (𝓝 0) := by
  have h1 : muCrit p κ < muCrit p κ + 1 := lt_add_one _
  have := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (l := atTop) (F := fun μ s => (P p κ μ s)⁻¹) (f := fun _ => 0)
    (fun s => (P p κ (muCrit p κ + 1) s)⁻¹)
    (Eventually.of_forall fun μ => (continuous_P hp κ μ).measurable.inv.aestronglyMeasurable)
    (by
      filter_upwards [eventually_ge_atTop (muCrit p κ + 1)] with μ hμ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact norm_inv_P_le hp h1 hμ (le_of_lt hs))
    (integrableOn_inv_P hp h1)
    (Eventually.of_forall fun s => by
      unfold P
      exact tendsto_inv_atTop_zero.comp <| tendsto_atTop_add_const_right _ _ <|
        tendsto_atTop_add_const_right _ _ tendsto_id)
  rw [integral_zero] at this
  exact this

private lemma exists_lt_T {p : ℝ} (hp : 1 < p) (κ L : ℝ) :
    ∃ μ, muCrit p κ < μ ∧ L < T p κ μ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq := one_lt_q hp
  set s₀ := (max κ 0 / p) ^ (p - 1) with hs₀
  have hs₀0 : 0 ≤ s₀ := Real.rpow_nonneg (div_nonneg (le_max_right _ _) hp0.le) _
  set D := p / (p - 1) * (s₀ + 1) ^ (p / (p - 1) - 1) with hD
  have hD0 : 0 < D := mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  set C := |κ| + (p - 1) * D with hC
  have hC0 : 0 < C := by
    have := mul_pos hp1 hD0
    positivity
  set ε := C * Real.exp (-(C * (L + 1))) with hε
  have hε0 : 0 < ε := mul_pos hC0 (Real.exp_pos _)
  have hμ : muCrit p κ < muCrit p κ + ε := lt_add_of_pos_right _ hε0
  refine ⟨_, hμ, ?_⟩
  have hpow : ∀ s ∈ Icc s₀ (s₀ + 1),
      s ^ (p / (p - 1)) - s₀ ^ (p / (p - 1)) ≤ D * (s - s₀) := by
    intro s hs
    have hd : ∀ x : ℝ, HasDerivAt (fun y => y ^ (p / (p - 1)))
        (p / (p - 1) * x ^ (p / (p - 1) - 1)) x := fun x =>
      Real.hasDerivAt_rpow_const (Or.inr hq.le)
    refine (convex_Icc s₀ (s₀ + 1)).image_sub_le_mul_sub_of_deriv_le
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_) s₀ (left_mem_Icc.2 (by linarith)) s hs hs.1
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hs₀0.trans hx.1.le) hx.2.le (by linarith)) (by linarith)
  have hle : ∀ s ∈ Icc s₀ (s₀ + 1), (ε + C * (s - s₀))⁻¹ ≤ (P p κ (muCrit p κ + ε) s)⁻¹ := by
    intro s hs
    refine inv_anti₀ ((P_pos_iff hp κ _).2 hμ s (hs₀0.trans hs.1)) ?_
    have h0 : P p κ (muCrit p κ + ε) s₀ = ε := by
      rw [hs₀, P_maximizer hp]; ring
    have h1 := mul_le_mul_of_nonneg_left (hpow s hs) hp1.le
    have h2 : -κ * (s - s₀) ≤ |κ| * (s - s₀) :=
      mul_le_mul_of_nonneg_right (neg_le_abs κ) (sub_nonneg.2 hs.1)
    unfold P at h0 ⊢
    rw [hC]
    linarith
  have hpos : ∀ s ∈ uIcc s₀ (s₀ + 1), 0 < ε + C * (s - s₀) := by
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    have := mul_nonneg hC0.le (sub_nonneg.2 hs.1)
    linarith
  have hint : IntervalIntegrable (fun s => (ε + C * (s - s₀))⁻¹) volume s₀ (s₀ + 1) :=
    (ContinuousOn.inv₀ (by fun_prop) fun s hs => (hpos s hs).ne').intervalIntegrable
  have hcalc : ∫ s in s₀..(s₀ + 1), (ε + C * (s - s₀))⁻¹
      = Real.log (ε + C) / C - Real.log ε / C := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => Real.log (ε + C * (s - s₀)) / C) (fun s hs => ?_) hint]
    · simp
    · have := (((((hasDerivAt_id s).sub_const s₀).const_mul C).const_add ε).log
        (hpos s hs).ne').div_const C
      refine this.congr_deriv ?_
      simp only [id]
      field_simp
  have hlog : L < Real.log (ε + C) / C - Real.log ε / C := by
    have h1 : Real.log ε = Real.log C - C * (L + 1) := by
      rw [hε, Real.log_mul hC0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have h2 : Real.log C ≤ Real.log (ε + C) := Real.log_le_log hC0 (by linarith)
    rw [div_sub_div_same, lt_div_iff₀ hC0, h1]
    linarith
  have hi := integrableOn_inv_P hp hμ
  have hsub : Ioc s₀ (s₀ + 1) ⊆ Ioi 0 := fun s hs => hs₀0.trans_lt hs.1
  calc L < ∫ s in s₀..(s₀ + 1), (ε + C * (s - s₀))⁻¹ := hcalc ▸ hlog
    _ ≤ ∫ s in s₀..(s₀ + 1), (P p κ (muCrit p κ + ε) s)⁻¹ :=
        intervalIntegral.integral_mono_on (by linarith) hint
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 (hi.mono_set hsub)) hle
    _ = ∫ s in Ioc s₀ (s₀ + 1), (P p κ (muCrit p κ + ε) s)⁻¹ :=
        intervalIntegral.integral_of_le (by linarith)
    _ ≤ T p κ (muCrit p κ + ε) := by
        refine setIntegral_mono_set hi ?_ (Eventually.of_forall hsub)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact inv_nonneg.2 ((P_pos_iff hp κ _).2 hμ s (le_of_lt hs)).le

/-- Every positive time is attained by exactly one `μ` above the critical value. -/
theorem existsUnique_mu {p : ℝ} (hp : 1 < p) (κ : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃! μ, muCrit p κ < μ ∧ T p κ μ = L := by
  obtain ⟨a, ha, haL⟩ := exists_lt_T hp κ L
  obtain ⟨b, hbL, hab⟩ :=
    (((tendsto_T_atTop hp κ).eventually_lt_const hL).and (eventually_ge_atTop a)).exists
  have hsub : Icc a b ⊆ Ioi (muCrit p κ) := fun x hx => ha.trans_le hx.1
  obtain ⟨μ, hμ, hT⟩ := intermediate_value_Icc' hab ((continuousOn_T hp κ).mono hsub)
    ⟨hbL.le, haL.le⟩
  refine ⟨μ, ⟨hsub hμ, hT⟩, fun ν hν => ?_⟩
  exact (T_strictAntiOn hp κ).injOn hν.1 (hsub hμ) (hν.2.trans hT.symm)

end HardyInterval
