module

public import problems.feldheim_tail_rate.lean.Bridge
public import problems.feldheim_tail_rate.lean.Core
public import problems.feldheim_tail_rate.lean.Construct

@[expose] public section

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace FeldheimRate

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- A quadratic recursion for the tail along doublings forces a linear cumulative hazard. -/
theorem linear_hazard (hu : ∀ z, 0 < tail μ z) {P : ℝ → ℝ} {C z₁ : ℝ} (hC0 : 0 ≤ C) (hz₁ : 0 < z₁)
    (hC : ∀ z, z₁ ≤ z → P (2 * z) ≤ C * P z) (hP : ∀ z, z₁ ≤ z → 1 ≤ C * P z)
    (hT : ∀ z, z₁ ≤ z → tail μ (2 * z) ≤ P z * tail μ z ^ 2)
    (hs : C * P z₁ * tail μ z₁ ≤ Real.exp (-1)) :
    ∀ z, z₁ ≤ z → 1 / (2 * z₁) * z ≤ hazard μ z := by
  have hge : ∀ k : ℕ, z₁ ≤ 2 ^ k * z₁ := fun k =>
    le_mul_of_one_le_left hz₁.le (one_le_pow₀ (by norm_num))
  have key : ∀ k : ℕ, C * P (2 ^ k * z₁) * tail μ (2 ^ k * z₁) ≤ Real.exp (-(2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      have e : (2 : ℝ) ^ (k + 1) * z₁ = 2 * (2 ^ k * z₁) := by ring
      rw [e]
      have a1 := hC _ (hge k)
      have a2 := hT _ (hge k)
      have a3 := hP _ (hge k)
      have a4 := (hu (2 ^ k * z₁)).le
      set p := P (2 ^ k * z₁)
      set t := tail μ (2 ^ k * z₁)
      have hp : 0 ≤ C * p := by linarith
      calc C * P (2 * (2 ^ k * z₁)) * tail μ (2 * (2 ^ k * z₁))
          ≤ C * (C * p) * (p * t ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left a1 hC0) a2 (hu _).le (by positivity)
        _ = (C * p * t) ^ 2 := by ring
        _ ≤ Real.exp (-(2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
        _ = Real.exp (-(2 : ℝ) ^ (k + 1)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have key2 : ∀ k : ℕ, (2 : ℝ) ^ k ≤ hazard μ (2 ^ k * z₁) := by
    intro k
    have h1 : tail μ (2 ^ k * z₁) ≤ Real.exp (-(2 : ℝ) ^ k) :=
      (le_mul_of_one_le_left (hu _).le (hP _ (hge k))).trans (key k)
    rw [tail_eq_exp hu, Real.exp_le_exp] at h1
    linarith
  intro z hz
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := z / z₁) (y := 2)
    ((one_le_div hz₁).mpr hz) (by norm_num)
  rw [le_div_iff₀ hz₁] at hk1
  rw [div_lt_iff₀ hz₁] at hk2
  calc 1 / (2 * z₁) * z ≤ 1 / (2 * z₁) * (2 ^ (k + 1) * z₁) := by gcongr
    _ = 2 ^ k := by field_simp; ring
    _ ≤ hazard μ (2 ^ k * z₁) := key2 k
    _ ≤ hazard μ z := hazard_mono hu hk1

/-- With at least linear cumulative hazard, no rate `φ = o(z)` with divergent `∫ φ⁻²` bounds the
crossing ratio. -/
theorem not_eventually_le (hu : ∀ z, 0 < tail μ z) {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hpos : ∀ z, 0 < φ z) (ho : φ =o[atTop] (fun z => z))
    (hdiv : ¬ IntegrableOn (fun z => 1 / φ z ^ 2) (Ioi 1)) {lam z₁ : ℝ} (hlam : 0 < lam)
    (hlin : ∀ z, z₁ ≤ z → lam * z ≤ hazard μ z) :
    ¬ ∀ᶠ z in atTop, ratio μ z ≤ φ z := by
  intro hR
  set Φ : ℝ → ℝ := fun z => max (φ z) 1 with hΦ
  set l := lam / 2 with hl
  have hl0 : 0 < l := by positivity
  have hsmall : ∀ᶠ z in atTop, Φ z ≤ l * z / 8 := by
    filter_upwards [ho.bound (show (0 : ℝ) < l / 8 by positivity), eventually_ge_atTop (8 / l),
      eventually_ge_atTop 0] with z h1 h2 h3
    rw [Real.norm_of_nonneg (hpos z).le, Real.norm_of_nonneg h3] at h1
    refine max_le (by linarith) ?_
    rw [div_le_iff₀ hl0] at h2
    linarith
  obtain ⟨a₁, ha₁⟩ := (hR.and (hsmall.and (eventually_ge_atTop (max 1 z₁)))).exists_forall_of_atTop
  have ha₁1 : 1 ≤ a₁ := (le_max_left _ _).trans (ha₁ a₁ le_rfl).2.2
  obtain ⟨a, haa, hstart⟩ : ∃ a, a₁ < a ∧ hazard μ a₁ + 1 < l * a := by
    refine ⟨max (a₁ + 1) ((hazard μ a₁ + 2) / l), lt_max_of_lt_left (by linarith), ?_⟩
    have := le_max_right (a₁ + 1) ((hazard μ a₁ + 2) / l)
    rw [div_le_iff₀ hl0] at this
    linarith
  have hΦm : Monotone Φ := fun x y h => max_le_max (hφ h) le_rfl
  have hΦ1 : ∀ z, 1 ≤ Φ z := fun z => le_max_right _ _
  have hd : ∃ b', a < b' ∧ 64 / l < ∫ u in a..b', 1 / Φ (2 * u) ^ 2 := by
    by_contra! hcon
    apply hdiv
    have hm : Antitone fun u => 1 / Φ (2 * u) ^ 2 := fun x y h => by
      have h1 := hΦm (show 2 * x ≤ 2 * y by linarith)
      have h2 := hΦ1 (2 * x)
      dsimp only
      gcongr
    have i1 : IntegrableOn (fun u => 1 / Φ (2 * u) ^ 2) (Ioi a) := by
      refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (64 / l) a (l := atTop)
        (b := fun b : ℝ => b) (fun b => ?_) tendsto_id ?_
      · exact (hm.intervalIntegrable (a := a) (b := max a b)).1.mono_set
          (Ioc_subset_Ioc_right (le_max_right _ _))
      · filter_upwards [eventually_gt_atTop a] with b hb
        refine le_trans (le_of_eq ?_) (hcon b hb)
        refine intervalIntegral.integral_congr fun u _ => ?_
        exact Real.norm_of_nonneg (by positivity)
    have i2 : IntegrableOn (fun u => 1 / Φ u ^ 2) (Ioi (2 * a)) :=
      (integrableOn_Ioi_comp_mul_left_iff (fun u => 1 / Φ u ^ 2) a (by norm_num)).mp i1
    have hm' : Antitone fun u => 1 / φ u ^ 2 := fun x y h => by
      have h1 := hφ h
      have h2 := hpos x
      dsimp only
      gcongr
    have i3 : IntegrableOn (fun u => 1 / φ u ^ 2) (Ioi (2 * a)) := by
      refine (i2.const_mul ((1 + 1 / φ (2 * a)) ^ 2)).mono' hm'.measurable.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun u hu' => ?_)
      have p0 := hpos u
      have p1 := hpos (2 * a)
      have p2 : φ (2 * a) ≤ φ u := hφ (le_of_lt hu')
      have p3 := hΦ1 u
      rw [Real.norm_of_nonneg (by positivity), mul_one_div, div_le_div_iff₀ (by positivity)
        (by positivity), one_mul, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have p4 : 1 ≤ 1 / φ (2 * a) * φ u := by
        rw [one_div, inv_mul_eq_div]; exact (one_le_div p1).mpr p2
      refine max_le ?_ ?_ <;> nlinarith
    have ha2 : (1 : ℝ) ≤ 2 * a := by linarith
    rw [← Ioc_union_Ioi_eq_Ioi ha2]
    exact ((hm'.intervalIntegrable (a := 1) (b := 2 * a)).1).union i3
  obtain ⟨z, s, hz, hs, -, hD, hinc⟩ := exists_window (hazard_mono hu) hΦm hΦ1 hl0 (by linarith)
    haa (fun z hz => (ha₁ z hz).2.1) hstart (by
      have := hlin a (((le_max_right _ _).trans (ha₁ a₁ le_rfl).2.2).trans haa.le)
      rw [hl]; linarith) hd
  have h1 := ratio_ge_window hu hs hD
  have h2 := (ha₁ z hz).1
  have h3 : φ z ≤ Φ z := le_max_left _ _
  have h4 := hΦ1 z
  have h5 : (0.36 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  nlinarith [mul_le_mul h5 hinc (by positivity) (Real.exp_pos _).le]

theorem tail_le_half (hu : ∀ z, 0 < tail μ z) : ∀ᶠ z in atTop, tail μ z ≤ 1 / 2 := by
  have := hu 0
  exact (tail_tendsto_zero (μ := μ)).eventually_le_const (by norm_num)

/-- **Exact criterion for a single law.** Let `φ` be nondecreasing, doubling and `o(z)`, with
`∫ φ⁻² = ∞`. For every nonnegative law of unbounded support, atoms allowed, the crossing ratio is
`O(φ)` if and only if `1 / P(X ≥ z)` is `O(φ)`. -/
theorem ratio_isBigO_iff (h0 : μ (Iio 0) = 0) (hu : ∀ z, 0 < tail μ z) {φ : ℝ → ℝ}
    (hφ : Monotone φ) (hpos : ∀ z, 0 < φ z) (hdbl : ∃ C, ∀ᶠ z in atTop, φ (2 * z) ≤ C * φ z)
    (ho : φ =o[atTop] (fun z => z)) (hdiv : ¬ IntegrableOn (fun z => 1 / φ z ^ 2) (Ioi 1)) :
    (ratio μ =O[atTop] φ) ↔ ((fun z => 1 / tail μ z) =O[atTop] φ) := by
  have hr0 : ∀ z, 0 ≤ ratio μ z := fun z => div_nonneg measureReal_nonneg measureReal_nonneg
  constructor
  · intro hR
    obtain ⟨K, hK0, hK⟩ := hR.exists_pos
    by_contra hT
    set ψ : ℝ → ℝ := fun z => K * φ z with hψ
    have hψpos : ∀ z, 0 < ψ z := fun z => mul_pos hK0 (hpos z)
    have hle : ∀ᶠ z in atTop, ratio μ z ≤ ψ z := by
      filter_upwards [hK.bound] with z hz
      rwa [Real.norm_of_nonneg (hr0 z), Real.norm_of_nonneg (hpos z).le] at hz
    obtain ⟨C, hC⟩ := hdbl
    set D := max C 1 + 1 / ψ 0 with hDdef
    have hψ0 := hψpos 0
    have hD0 : 0 < D := by have := le_max_right C 1; positivity
    obtain ⟨z₀, hz₀⟩ := (hle.and (hC.and ((tail_le_half hu).and
      (eventually_ge_atTop 1)))).exists_forall_of_atTop
    have hfreq : ∃ z₁, z₀ ≤ z₁ ∧ D * ψ z₁ * tail μ z₁ ≤ Real.exp (-1) := by
      by_contra! hcon
      apply hT
      refine IsBigO.of_bound (D * K * Real.exp 1) ?_
      filter_upwards [eventually_ge_atTop z₀] with z hz
      have h1 := hcon z hz
      have h2 := hu z
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hpos z).le,
        div_le_iff₀ h2]
      have h3 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
      have h4 := mul_lt_mul_of_pos_right h1 (Real.exp_pos 1)
      rw [h3] at h4
      calc (1 : ℝ) ≤ D * ψ z * tail μ z * Real.exp 1 := h4.le
        _ = D * K * Real.exp 1 * φ z * tail μ z := by simp only [hψ]; ring
    obtain ⟨z₁, hz₁, hs⟩ := hfreq
    have hz₁1 : 1 ≤ z₁ := (hz₀ z₁ hz₁).2.2.2
    have hlin := linear_hazard hu (P := ψ) (C := D) hD0.le (by linarith) (fun z hz => by
        have h1 := (hz₀ z (hz₁.trans hz)).2.1
        have h2 : C ≤ D := (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
        calc ψ (2 * z) ≤ K * (C * φ z) := mul_le_mul_of_nonneg_left h1 hK0.le
          _ = C * ψ z := by simp only [hψ]; ring
          _ ≤ D * ψ z := mul_le_mul_of_nonneg_right h2 (hψpos z).le)
      (fun z hz => by
        have h1 : ψ 0 ≤ ψ z := mul_le_mul_of_nonneg_left (hφ (by linarith)) hK0.le
        have h2 : 1 / ψ 0 ≤ D := le_add_of_nonneg_left (by positivity)
        calc (1 : ℝ) = 1 / ψ 0 * ψ 0 := by field_simp
          _ ≤ D * ψ z := mul_le_mul h2 h1 hψ0.le hD0.le)
      (fun z hz => by
        have h1 := hz₀ z (hz₁.trans hz)
        have h2 := (ratio_ge_double hu h0 (by linarith) h1.2.2.1).trans h1.1
        rwa [div_le_iff₀ (pow_pos (hu z) 2)] at h2) hs
    refine not_eventually_le hu (fun x y h => mul_le_mul_of_nonneg_left (hφ h) hK0.le) hψpos
      (ho.const_mul_left K) (fun hint => hdiv ?_) (by positivity) hlin hle
    refine (hint.const_mul (K ^ 2)).congr (.of_forall fun z => ?_)
    have := hpos z
    field_simp
  · intro hT
    refine IsBigO.trans (IsBigO.of_bound 2 (.of_forall fun z => ?_)) hT
    rw [Real.norm_of_nonneg (hr0 z), Real.norm_of_nonneg (one_div_nonneg.mpr (hu z).le)]
    simpa [div_eq_mul_inv] using ratio_le (μ := μ) hu (z := z)

/-- **Forced growth under a finite mean.** For every nondecreasing `φ = o(z)` with `∫ φ⁻² = ∞`,
the crossing ratio of a nonnegative law of unbounded support and finite mean exceeds every multiple
of `φ` at arbitrarily large thresholds. -/
theorem frequently_gt_of_integrable (h0 : μ (Iio 0) = 0) (hu : ∀ z, 0 < tail μ z)
    (hmean : Integrable (fun x => x) μ) {φ : ℝ → ℝ} (hφ : Monotone φ) (hpos : ∀ z, 0 < φ z)
    (ho : φ =o[atTop] (fun z => z)) (hdiv : ¬ IntegrableOn (fun z => 1 / φ z ^ 2) (Ioi 1)) (K : ℝ) :
    ∃ᶠ z in atTop, K * φ z < ratio μ z := by
  by_contra hcon
  rw [not_frequently] at hcon
  set L := max K 1 with hL
  have hL0 : 0 < L := lt_max_of_lt_right one_pos
  set ψ : ℝ → ℝ := fun z => L * φ z with hψ
  have hle : ∀ᶠ z in atTop, ratio μ z ≤ ψ z := by
    filter_upwards [hcon] with z hz
    exact (not_lt.mp hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos z).le)
  have hψo : ψ =o[atTop] (fun z => z) := ho.const_mul_left L
  have hψz : ∀ᶠ z in atTop, ψ z ≤ z := by
    filter_upwards [hψo.bound one_pos, eventually_ge_atTop 0] with z h1 h2
    rw [Real.norm_of_nonneg (mul_pos hL0 (hpos z)).le, Real.norm_of_nonneg h2, one_mul] at h1
    exact h1
  have hzT : Tendsto (fun z => z * tail μ z) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ => ∫ x in Ici z, x ∂μ) atTop (𝓝 0) := by
      have := tendsto_setIntegral_of_antitone (μ := μ) (s := fun z : ℝ => Ici z)
        (fun z => measurableSet_Ici) (fun a b h => Ici_subset_Ici.mpr h) ⟨0, hmean.integrableOn⟩
      have he : ⋂ z : ℝ, Ici z = ∅ := by
        ext x; simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
        exact ⟨x + 1, by linarith⟩
      simpa [he] using this
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 0] with z hz using mul_nonneg hz (hu z).le
    · filter_upwards with z
      have h2 : ∫ _ in Ici z, z ∂μ ≤ ∫ x in Ici z, x ∂μ :=
        setIntegral_mono_on (integrable_const z).integrableOn hmean.integrableOn measurableSet_Ici
          fun x hx => hx
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h2
      exact h2
  obtain ⟨z₁, hz₁⟩ := (hle.and (hψz.and ((tail_le_half hu).and ((eventually_ge_atTop 1).and
    (hzT.eventually_le_const (show 0 < Real.exp (-1) / 2 by positivity)))))).exists_forall_of_atTop
  have h1z := (hz₁ z₁ le_rfl).2.2.2.1
  have hlin := linear_hazard hu (P := fun z => z) (C := 2) (z₁ := z₁) (by norm_num) (by linarith)
    (fun z _ => le_rfl) (fun z hz => by linarith) (fun z hz => by
      have h1 := hz₁ z hz
      have h2 := ((ratio_ge_double hu h0 (by linarith) h1.2.2.1).trans h1.1).trans h1.2.1
      rwa [div_le_iff₀ (pow_pos (hu z) 2)] at h2)
    (by have := (hz₁ z₁ le_rfl).2.2.2.2; linarith)
  refine not_eventually_le hu (fun x y h => mul_le_mul_of_nonneg_left (hφ h) hL0.le)
    (fun z => mul_pos hL0 (hpos z)) hψo (fun hint => hdiv ?_) (by positivity) hlin hle
  refine (hint.const_mul (L ^ 2)).congr (.of_forall fun z => ?_)
  have := hpos z
  field_simp

/-- **Classification of the rates compatible with a finite mean.** For nondecreasing `φ = o(z)`,
some nonnegative law of unbounded support and finite mean has crossing ratio `O(φ)` if and only if
`∫ φ⁻² < ∞`. -/
theorem exists_isBigO_iff_integrable {φ : ℝ → ℝ} (hφ : Monotone φ) (hpos : ∀ z, 0 < φ z)
    (ho : φ =o[atTop] (fun z => z)) :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Iio 0) = 0 ∧ (∀ z, 0 < tail μ z) ∧
      Integrable (fun x => x) μ ∧ ratio μ =O[atTop] φ) ↔
      IntegrableOn (fun z => 1 / φ z ^ 2) (Ioi 1) := by
  constructor
  · rintro ⟨μ, hμ, h0, hu, hmean, hR⟩
    by_contra hdiv
    obtain ⟨K, hK⟩ := hR.bound
    refine (frequently_gt_of_integrable h0 hu hmean hφ hpos ho hdiv K) ?_
    filter_upwards [hK] with z hz
    rw [Real.norm_of_nonneg (hpos z).le] at hz
    exact not_lt.mpr ((Real.le_norm_self _).trans hz)
  · intro hint
    obtain ⟨μ, hμ, -, h0, hu, ⟨δ, hδ, hexp⟩, hle⟩ := exists_law_of_integrable hφ hpos hint
    refine ⟨μ, hμ, h0, hu, ?_, IsBigO.of_bound 1 ?_⟩
    · refine (hexp.const_mul (1 / δ)).mono' measurable_id.aestronglyMeasurable ?_
      have h1 : ∀ᵐ x ∂μ, 0 ≤ x := by
        rw [ae_iff]; simpa [Iio] using h0
      filter_upwards [h1] with x hx
      rw [Real.norm_of_nonneg hx, one_div, inv_mul_eq_div, le_div_iff₀ hδ]
      have := Real.add_one_le_exp (δ * x)
      linarith
    · filter_upwards [hle] with z hz
      have hr : 0 ≤ ratio μ z := div_nonneg measureReal_nonneg measureReal_nonneg
      rw [Real.norm_of_nonneg hr, Real.norm_of_nonneg (hpos z).le, one_mul]
      exact hz

end FeldheimRate
