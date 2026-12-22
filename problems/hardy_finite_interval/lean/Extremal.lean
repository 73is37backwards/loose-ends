module

public import problems.hardy_finite_interval.lean.Basic

/-!
# The extremal of the Hardy inequality on a finite interval

When the passage time `T` of `w' = -P(w)` equals `log (b / a)`, we solve this equation and build
from it the functions `F` and `φ = F'` satisfying the two integral equations of the extremal.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HardyInterval

private lemma continuous_P {p : ℝ} (hp : 1 < p) (κ μ : ℝ) : Continuous (P p κ μ) := by
  have hq : 0 ≤ p / (p - 1) := div_nonneg (by linarith) (by linarith)
  unfold P
  exact (continuous_const.sub (continuous_const.mul continuous_id)).add
    (continuous_const.mul (Real.continuous_rpow_const hq))

/-- The primitive from `0` of a function continuous on `[0, ∞)`. -/
private lemma hasDerivAt_primitive {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) {s : ℝ}
    (hs : 0 < s) : HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, g r) (g s) s := by
  have hg' : ContinuousOn g (Ioi 0) := hg.mono Ioi_subset_Ici_self
  refine intervalIntegral.integral_hasDerivAt_right ?_
    (hg'.stronglyMeasurableAtFilter isOpen_Ioi s hs) (hg'.continuousAt (Ioi_mem_nhds hs))
  refine (hg.mono ?_).intervalIntegrable
  rw [uIcc_of_le hs.le]
  exact Icc_subset_Ici_self

private lemma intervalIntegrable_of_Ici {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) : IntervalIntegrable g volume s t := by
  have h : uIcc s t ⊆ Ici 0 := fun r hr => (le_min hs ht).trans (show min s t ≤ r from hr.1)
  exact (hg.mono h).intervalIntegrable

/-- The integral of `r ^ (q - 1) / P r` diverges at infinity. -/
private lemma tendsto_primitive_atTop {p κ μ : ℝ} (hp : 1 < p)
    (hP : ∀ s, 0 ≤ s → 0 < P p κ μ s)
    (hg : ContinuousOn (fun r => r ^ (p / (p - 1) - 1) / P p κ μ r) (Ici 0)) :
    Tendsto (fun s => ∫ r in (0 : ℝ)..s, r ^ (p / (p - 1) - 1) / P p κ μ r) atTop atTop := by
  set q := p / (p - 1) with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ (by linarith)]; linarith
  have hμ : 0 < μ := by
    have h := hP 0 le_rfl
    have h0 : (0 : ℝ) ^ q = 0 := Real.zero_rpow (by linarith)
    simpa [P, ← hq, h0] using h
  set C := μ + |κ| + (p - 1) with hC
  have hC0 : 0 < C := by have := abs_nonneg κ; linarith
  have hPle : ∀ r, 1 ≤ r → P p κ μ r ≤ C * r ^ q := by
    intro r hr
    have h1 : r ≤ r ^ q := by
      simpa using Real.rpow_le_rpow_of_exponent_le hr hq1
    have h2 : μ ≤ μ * r ^ q := le_mul_of_one_le_right hμ.le (hr.trans h1)
    have h3 : -κ * r ≤ |κ| * r ^ q :=
      mul_le_mul (neg_le_abs κ) h1 (by linarith) (abs_nonneg κ)
    simp only [P, ← hq, hC]
    linarith
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_log_atTop.atTop_div_const hC0)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  have h01 : 0 ≤ ∫ r in (0 : ℝ)..1, r ^ (q - 1) / P p κ μ r :=
    intervalIntegral.integral_nonneg zero_le_one fun r hr =>
      div_nonneg (Real.rpow_nonneg hr.1 _) (hP r hr.1).le
  have hle : ∫ r in (1 : ℝ)..s, C⁻¹ * r⁻¹ ≤ ∫ r in (1 : ℝ)..s, r ^ (q - 1) / P p κ μ r := by
    refine intervalIntegral.integral_mono_on hs ?_
      (intervalIntegrable_of_Ici hg zero_le_one (by linarith)) fun r hr => ?_
    · refine (intervalIntegral.intervalIntegrable_inv (fun r hr => ?_) continuousOn_id).const_mul _
      rw [uIcc_of_le hs] at hr
      exact (zero_lt_one.trans_le hr.1).ne'
    · have hr0 : 0 < r := zero_lt_one.trans_le hr.1
      rw [le_div_iff₀ (hP r hr0.le), Real.rpow_sub_one hr0.ne']
      calc C⁻¹ * r⁻¹ * P p κ μ r ≤ C⁻¹ * r⁻¹ * (C * r ^ q) := by
            gcongr
            exact hPle r hr.1
        _ = r ^ q / r := by field_simp
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos (by linarith),
    div_one, inv_mul_eq_div] at hle
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_Ici hg le_rfl zero_le_one)
    (intervalIntegrable_of_Ici hg zero_le_one (by linarith))]
  linarith

/-- The solution of `w' = -P(w) / x` on `(a, b)` going from `∞` to `0`. -/
private lemma exists_riccati {p κ μ a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hab : a < b)
    (hP : ∀ s, 0 ≤ s → 0 < P p κ μ s) (hT : T p κ μ = Real.log (b / a)) :
    ∃ w : ℝ → ℝ, (∀ x ∈ Ioo a b, 0 < w x) ∧
      (∀ x ∈ Ioo a b, HasDerivAt w (-(P p κ μ (w x)) / x) x) ∧
      Tendsto w (𝓝[>] a) atTop ∧ Tendsto w (𝓝[<] b) (𝓝 0) := by
  have hb : 0 < b := ha.trans hab
  have hL : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).2 hab)
  have hg : ContinuousOn (fun r => (P p κ μ r)⁻¹) (Ici 0) :=
    (continuous_P hp κ μ).continuousOn.inv₀ fun r hr => (hP r hr).ne'
  set I : ℝ → ℝ := fun u => ∫ r in (0 : ℝ)..u, (P p κ μ r)⁻¹ with hI
  have hI0 : I 0 = 0 := intervalIntegral.integral_same
  have hmono : StrictMonoOn I (Ici 0) := by
    intro s hs t ht hst
    have h := intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_of_Ici hg le_rfl ht) (intervalIntegrable_of_Ici hg le_rfl hs)
    have hpos : 0 < ∫ r in s..t, (P p κ μ r)⁻¹ :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_of_Ici hg hs ht)
        (fun r hr => inv_pos.2 (hP r (le_trans hs hr.1.le))) hst
    simp only [hI]
    linarith
  have hint : IntegrableOn (fun r => (P p κ μ r)⁻¹) (Ioi 0) := by
    by_contra h
    exact hL.ne' (hT.symm.trans (integral_undef h))
  have hIlim : Tendsto I atTop (𝓝 (Real.log (b / a))) :=
    hT ▸ intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hIcont : ∀ u, 0 ≤ u → ContinuousOn I (Icc 0 u) := by
    intro u hu
    have h := intervalIntegral.continuousOn_primitive_interval
      (μ := volume) (a := 0) (b := u) (f := fun r => (P p κ μ r)⁻¹)
      (by
        rw [uIcc_of_le hu]
        exact (hg.mono Icc_subset_Ici_self).integrableOn_Icc)
    rwa [uIcc_of_le hu] at h
  have hex : ∀ x ∈ Ioo a b, ∃ s ∈ Ioi (0 : ℝ), I s = Real.log (b / x) := by
    intro x hx
    have hx0 : 0 < x := ha.trans hx.1
    have h0 : 0 < Real.log (b / x) := Real.log_pos ((one_lt_div hx0).2 hx.2)
    have h1 : Real.log (b / x) < Real.log (b / a) :=
      Real.log_lt_log (div_pos hb hx0) (div_lt_div_of_pos_left hb ha hx.1)
    obtain ⟨u, hu, hu0⟩ :=
      ((hIlim.eventually_const_lt h1).and (eventually_ge_atTop (0 : ℝ))).exists
    obtain ⟨s, hs, hsI⟩ := intermediate_value_Icc hu0 (hIcont u hu0)
      (show Real.log (b / x) ∈ Icc (I 0) (I u) from ⟨by rw [hI0]; exact h0.le, hu.le⟩)
    refine ⟨s, lt_of_le_of_ne hs.1 ?_, hsI⟩
    rintro rfl
    exact h0.ne (hI0.symm.trans hsI)
  set w : ℝ → ℝ := fun x => Function.invFunOn I (Ioi 0) (Real.log (b / x)) with hw
  have hwpos : ∀ x ∈ Ioo a b, 0 < w x := fun x hx => Function.invFunOn_mem (hex x hx)
  have hIw : ∀ x ∈ Ioo a b, I (w x) = Real.log (b / x) := fun x hx =>
    Function.invFunOn_eq (hex x hx)
  have hlt : ∀ x ∈ Ioo a b, ∀ u, 0 ≤ u → I u < Real.log (b / x) → u < w x := by
    intro x hx u hu h
    rw [← hIw x hx] at h
    exact (hmono.lt_iff_lt hu (hwpos x hx).le).1 h
  have hgt : ∀ x ∈ Ioo a b, ∀ u, 0 ≤ u → Real.log (b / x) < I u → w x < u := by
    intro x hx u hu h
    rw [← hIw x hx] at h
    exact (hmono.lt_iff_lt (hwpos x hx).le hu).1 h
  have hlog : ∀ x, 0 < x → ContinuousAt (fun y => Real.log (b / y)) x := fun x hx =>
    (continuousAt_const.div continuousAt_id hx.ne').log (div_pos hb hx).ne'
  have hwcont : ∀ x ∈ Ioo a b, ContinuousAt w x := by
    intro x hx
    have hx0 : 0 < x := ha.trans hx.1
    have hmem : ∀ᶠ y in 𝓝 x, y ∈ Ioo a b := Ioo_mem_nhds hx.1 hx.2
    refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
    · rcases lt_or_ge l 0 with hl0 | hl0
      · filter_upwards [hmem] with y hy using hl0.trans (hwpos y hy)
      have h : I l < Real.log (b / x) :=
        hIw x hx ▸ hmono hl0 (mem_Ici.2 (hwpos x hx).le) hl
      filter_upwards [hmem, (hlog x hx0).eventually_const_lt h] with y hy h'
        using hlt y hy l hl0 h'
    · have hu0 : 0 ≤ u := (hwpos x hx).le.trans hu.le
      have h : Real.log (b / x) < I u :=
        hIw x hx ▸ hmono (mem_Ici.2 (hwpos x hx).le) hu0 hu
      filter_upwards [hmem, (hlog x hx0).eventually_lt_const h] with y hy h'
        using hgt y hy u hu0 h'
  refine ⟨w, hwpos, fun x hx => ?_, ?_, ?_⟩
  · have hx0 : 0 < x := ha.trans hx.1
    have hPw : 0 < P p κ μ (w x) := hP _ (hwpos x hx).le
    have hf : HasDerivAt (fun s => b * Real.exp (-I s)) (-(x / P p κ μ (w x))) (w x) := by
      have h := ((hasDerivAt_primitive hg (hwpos x hx)).neg.exp).const_mul b
      refine h.congr_deriv ?_
      have hexp : Real.exp (-I (w x)) = x / b := by
        rw [hIw x hx, Real.exp_neg, Real.exp_log (div_pos hb hx0), inv_div]
      change b * (Real.exp (-I (w x)) * -(P p κ μ (w x))⁻¹) = _
      rw [hexp]
      field_simp
    have h := HasDerivAt.of_local_left_inverse (hwcont x hx) hf
      (neg_ne_zero.2 (div_pos hx0 hPw).ne') (by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        have hy0 : 0 < y := ha.trans hy.1
        rw [hIw y hy, Real.exp_neg, Real.exp_log (div_pos hb hy0), inv_div]
        field_simp)
    refine h.congr_deriv ?_
    rw [inv_neg, inv_div, neg_div]
  · refine tendsto_atTop.2 fun u => ?_
    have hu0 : (0 : ℝ) ≤ max u 0 := le_max_right _ _
    have hIu : I (max u 0) < Real.log (b / a) := by
      have h1 : I (max u 0) < I (max u 0 + 1) :=
        hmono hu0 (mem_Ici.2 (by linarith)) (lt_add_one _)
      refine h1.trans_le (ge_of_tendsto hIlim ?_)
      filter_upwards [eventually_ge_atTop (max u 0 + 1)] with t ht
      exact hmono.monotoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) ht
    filter_upwards [Ioo_mem_nhdsGT hab,
      ((hlog a ha).eventually_const_lt hIu).filter_mono nhdsWithin_le_nhds] with x hx h
    exact (le_max_left _ _).trans (hlt x hx _ hu0 h).le
  · refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
    · filter_upwards [Ioo_mem_nhdsLT hab] with x hx using hl.trans (hwpos x hx)
    · have h : Real.log (b / b) < I u := by
        rw [div_self hb.ne', Real.log_one, ← hI0]
        exact hmono self_mem_Ici hu.le hu
      filter_upwards [Ioo_mem_nhdsLT hab,
        ((hlog b hb).eventually_lt_const h).filter_mono nhdsWithin_le_nhds] with x hx h'
      exact hgt x hx u hu.le h'

/-- If the passage time is `log (b / a)`, the extremal functions `F` and `φ = F'` exist. -/
theorem exists_extremal {p θ a b μ : ℝ} (hp : 1 < p) (ha : 0 < a) (hab : a < b)
    (hP : ∀ s, 0 ≤ s → 0 < P p (p - 1 - θ) μ s)
    (hT : T p (p - 1 - θ) μ = Real.log (b / a)) :
    ∃ F φ : ℝ → ℝ, Measurable φ ∧ (∀ x ∈ Ioo a b, 0 < F x) ∧ (∃ M, ∀ x ∈ Ioo a b, F x ≤ M) ∧
      (∀ x ∈ Ioo a b, 0 < φ x) ∧
      (∀ x ∈ Ioo a b, ∫⁻ t in Ioo a x, ENNReal.ofReal (φ t) = ENNReal.ofReal (F x)) ∧
      (∀ t ∈ Ioo a b, ∫⁻ x in Ioo t b, ENNReal.ofReal (F x ^ (p - 1) * x ^ (θ - p)) =
        ENNReal.ofReal (t ^ θ * φ t ^ (p - 1) / μ)) := by
  classical
  obtain ⟨w, hwpos, hwd, hwa, hwb⟩ := exists_riccati hp ha hab hP hT
  have hp1 : 0 < p - 1 := by linarith
  set κ := p - 1 - θ with hκ
  set q := p / (p - 1) with hq
  have hq1 : q - 1 = 1 / (p - 1) := by rw [hq]; field_simp; ring
  have hq10 : 0 < q - 1 := hq1 ▸ one_div_pos.2 hp1
  have hμ : 0 < μ := by
    have h := hP 0 le_rfl
    have h0 : (0 : ℝ) ^ q = 0 := Real.zero_rpow (by linarith)
    simpa [P, ← hq, h0] using h
  have hg : ContinuousOn (fun r => r ^ (q - 1) / P p κ μ r) (Ici 0) :=
    (Real.continuous_rpow_const hq10.le).continuousOn.div (continuous_P hp κ μ).continuousOn
      fun r hr => (hP r hr).ne'
  set H : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, r ^ (q - 1) / P p κ μ r with hH
  have hH0 : ∀ s, 0 ≤ s → 0 ≤ H s := fun s hs =>
    intervalIntegral.integral_nonneg hs fun r hr =>
      div_nonneg (Real.rpow_nonneg hr.1 _) (hP r hr.1).le
  set F : ℝ → ℝ := (Ioo a b).indicator fun x => Real.exp (-H (w x)) with hF
  set φ : ℝ → ℝ := (Ioo a b).indicator fun x => F x * w x ^ (q - 1) / x with hφ
  have hFeq : ∀ x ∈ Ioo a b, F x = Real.exp (-H (w x)) := fun x hx => indicator_of_mem hx _
  have hφeq : ∀ x ∈ Ioo a b, φ x = F x * w x ^ (q - 1) / x := fun x hx =>
    indicator_of_mem hx _
  have hFpos : ∀ x ∈ Ioo a b, 0 < F x := fun x hx => hFeq x hx ▸ Real.exp_pos _
  have hFle : ∀ x ∈ Ioo a b, F x ≤ 1 := fun x hx => by
    rw [hFeq x hx, Real.exp_le_one_iff, neg_nonpos]
    exact hH0 _ (hwpos x hx).le
  have hφpos : ∀ x ∈ Ioo a b, 0 < φ x := fun x hx => by
    rw [hφeq x hx]
    exact div_pos (mul_pos (hFpos x hx) (Real.rpow_pos_of_pos (hwpos x hx) _)) (ha.trans hx.1)
  have hFd : ∀ x ∈ Ioo a b, HasDerivAt F (φ x) x := by
    intro x hx
    have hx0 : 0 < x := ha.trans hx.1
    have hPw : P p κ μ (w x) ≠ 0 := (hP _ (hwpos x hx).le).ne'
    have h := (((hasDerivAt_primitive hg (hwpos x hx)).comp x (hwd x hx)).neg).exp
    have h' : HasDerivAt F _ x := h.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hFeq y hy)
    refine h'.congr_deriv ?_
    rw [hφeq x hx, hFeq x hx]
    simp only [Pi.neg_apply, Function.comp_apply, hH]
    field_simp
  have hwc : ContinuousOn w (Ioo a b) := fun x hx => (hwd x hx).continuousAt.continuousWithinAt
  have hFc : ContinuousOn F (Ioo a b) := fun x hx => (hFd x hx).continuousAt.continuousWithinAt
  have hφm : Measurable φ := by
    rw [hφ, ← piecewise_eq_indicator]
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const measurableSet_Ioo
    exact (hFc.mul (hwc.rpow_const fun _ _ => Or.inr hq10.le)).div continuousOn_id
      fun x hx => (ha.trans hx.1).ne'
  have hFa : Tendsto F (𝓝[>] a) (𝓝 0) := by
    have h : Tendsto (fun x => Real.exp (-H (w x))) (𝓝[>] a) (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_primitive_atTop hp hP hg).comp hwa)
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hab] with x hx using (hFeq x hx).symm
  refine ⟨F, φ, hφm, hFpos, ⟨1, hFle⟩, hφpos, fun x hx => ?_, fun t ht => ?_⟩
  · have hsub : Ioo a x ⊆ Ioo a b := Ioo_subset_Ioo_right hx.2.le
    have hFa0 : F a = 0 := indicator_of_notMem left_notMem_Ioo _
    have hcont : ContinuousOn F (Icc a x) := by
      intro y hy
      rcases hy.1.eq_or_lt with rfl | hay
      · refine (continuousWithinAt_Ioi_iff_Ici.1 ?_).mono Icc_subset_Ici_self
        rw [ContinuousWithinAt, hFa0]
        exact hFa
      · exact (hFd y ⟨hay, hy.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt
    have hd : ∀ y ∈ Ioo a x, HasDerivAt F (φ y) y := fun y hy => hFd y (hsub hy)
    have h0 : ∀ y ∈ Ioo a x, 0 ≤ φ y := fun y hy => (hφpos y (hsub hy)).le
    have hi := intervalIntegral.integrableOn_deriv_of_nonneg hcont hd h0
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1.le hcont hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).2 hi)
    rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo, hFa0,
      sub_zero] at heq
    rw [← heq, ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ioo_subset_Ioc_self)]
    exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ h0)
  · have hb : 0 < b := ha.trans hab
    have hsub : Ioo t b ⊆ Ioo a b := Ioo_subset_Ioo_left ht.1.le
    set G : ℝ → ℝ := (Ioo a b).indicator fun x => w x * F x ^ (p - 1) * x ^ (-κ) with hG
    have hGeq : ∀ x ∈ Ioo a b, G x = w x * F x ^ (p - 1) * x ^ (-κ) := fun x hx =>
      indicator_of_mem hx _
    set g : ℝ → ℝ := fun x => μ * (F x ^ (p - 1) * x ^ (θ - p)) with hgdef
    have hGd : ∀ x ∈ Ioo a b, HasDerivAt (fun y => -G y) (g x) x := by
      intro x hx
      have hx0 : 0 < x := ha.trans hx.1
      have h := ((hwd x hx).mul ((hFd x hx).rpow_const (p := p - 1)
        (Or.inl (hFpos x hx).ne'))).mul (Real.hasDerivAt_rpow_const (p := -κ) (Or.inl hx0.ne'))
      have h' : HasDerivAt G _ x := h.congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hGeq y hy)
      refine h'.neg.congr_deriv ?_
      have e1 : -κ - 1 = θ - p := by rw [hκ]; ring
      have e2 : x ^ (-κ) = x ^ (θ - p) * x := by
        rw [← e1, Real.rpow_sub_one hx0.ne']; field_simp
      have e3 : w x ^ q = w x ^ (q - 1) * w x := by
        rw [Real.rpow_sub_one (hwpos x hx).ne']
        field_simp [(hwpos x hx).ne']
      have e4 : F x ^ (p - 1 - 1) = F x ^ (p - 1) / F x := Real.rpow_sub_one (hFpos x hx).ne' _
      have hF0 := (hFpos x hx).ne'
      simp only [Pi.mul_apply, hgdef, e1, e2, e4, hφeq x hx, P, ← hq, e3]
      field_simp
      ring
    have hGb : Tendsto G (𝓝[<] b) (𝓝 0) := by
      have h1 : Tendsto (fun x => w x * b ^ (0 : ℝ)) (𝓝[<] b) (𝓝 0) := by simpa using hwb
      have h2 : Tendsto (fun x => w x * x ^ (-κ)) (𝓝[<] b) (𝓝 (0 * b ^ (-κ))) :=
        hwb.mul ((Real.continuousAt_rpow_const b (-κ) (Or.inl hb.ne')).tendsto.mono_left
          nhdsWithin_le_nhds)
      rw [zero_mul] at h2
      refine squeeze_zero' ?_ ?_ h2
      · filter_upwards [Ioo_mem_nhdsLT hab] with x hx
        rw [hGeq x hx]
        have := (hwpos x hx).le
        have := (hFpos x hx).le
        have : 0 ≤ x := (ha.trans hx.1).le
        positivity
      · filter_upwards [Ioo_mem_nhdsLT hab] with x hx
        have hx0 : 0 < x := ha.trans hx.1
        rw [hGeq x hx]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
        exact mul_le_of_le_one_right (hwpos x hx).le
          (Real.rpow_le_one (hFpos x hx).le (hFle x hx) hp1.le)
    have hGb0 : G b = 0 := indicator_of_notMem right_notMem_Ioo _
    have hcont : ContinuousOn (fun y => -G y) (Icc t b) := by
      refine ContinuousOn.neg (f := G) fun y hy => ?_
      rcases hy.2.eq_or_lt with rfl | hyb
      · refine (continuousWithinAt_Iio_iff_Iic.1 ?_).mono Icc_subset_Iic_self
        rw [ContinuousWithinAt, hGb0]
        exact hGb
      · have h := (hGd y ⟨ht.1.trans_le hy.1, hyb⟩).neg.continuousAt
        exact (h.congr (Eventually.of_forall fun z => neg_neg (G z))).continuousWithinAt
    have hd : ∀ y ∈ Ioo t b, HasDerivAt (fun y => -G y) (g y) y := fun y hy => hGd y (hsub hy)
    have h0 : ∀ y ∈ Ioo t b, 0 ≤ g y := fun y hy => by
      have := (hFpos y (hsub hy)).le
      have : 0 ≤ y := (ha.trans (hsub hy).1).le
      simp only [hgdef]
      positivity
    have hi := intervalIntegral.integrableOn_deriv_of_nonneg hcont hd h0
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2.le hcont hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2.le).2 hi)
    rw [intervalIntegral.integral_of_le ht.2.le, integral_Ioc_eq_integral_Ioo, hGb0,
      neg_zero, zero_sub, neg_neg] at heq
    have hGt : t ^ θ * φ t ^ (p - 1) = G t := by
      have ht0 : 0 < t := ha.trans ht.1
      have hF0 := (hFpos t ht).le
      have hw0 := (hwpos t ht).le
      have e1 : (w t ^ (q - 1)) ^ (p - 1) = w t := by
        rw [hq1, one_div, Real.rpow_inv_rpow hw0 hp1.ne']
      have e2 : t ^ (-κ) = t ^ θ / t ^ (p - 1) := by
        rw [← Real.rpow_sub ht0, hκ]; ring_nf
      rw [hGeq t ht, hφeq t ht, Real.div_rpow (by positivity) ht0.le,
        Real.mul_rpow hF0 (by positivity), e1, e2]
      ring
    have hgi : IntegrableOn (fun x => F x ^ (p - 1) * x ^ (θ - p)) (Ioo t b) := by
      refine IntegrableOn.congr_fun
        (Integrable.const_mul (hi.mono_set Ioo_subset_Ioc_self) μ⁻¹) (fun x _ => ?_)
        measurableSet_Ioo
      simp only [hgdef]
      rw [inv_mul_cancel_left₀ hμ.ne']
    have hval : ∫ x in Ioo t b, F x ^ (p - 1) * x ^ (θ - p) = t ^ θ * φ t ^ (p - 1) / μ := by
      rw [hGt, ← heq]
      simp only [hgdef]
      rw [integral_const_mul]
      field_simp
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hgi]
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_)
    have := (hFpos x (hsub hx)).le
    have : 0 ≤ x := (ha.trans (hsub hx).1).le
    positivity

end HardyInterval
