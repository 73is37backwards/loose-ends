module

public import problems.homogeneous_finite_sections.lean.Basic
public import problems.homogeneous_finite_sections.lean.Schur

/-!
# Upper bound for the norm of a convolution operator on a long interval

The Schur test with explicit sine-shaped test functions gives the second order upper bound
`M - (2 π² S / (p q) - ε) / L²` for the norm on `L_p(0, L)`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HomogeneousSections

/-- Test profile `t ↦ sin (w (t + η))`. -/
private noncomputable def upPhi (w η t : ℝ) : ℝ := Real.sin (w * (t + η))

/-- Logarithmic derivative of `upPhi`. -/
private noncomputable def upLog (w η t : ℝ) : ℝ :=
  w * Real.cos (w * (t + η)) / upPhi w η t

private lemma hasDerivAt_upPhi (w η t : ℝ) :
    HasDerivAt (upPhi w η) (w * Real.cos (w * (t + η))) t := by
  have h : HasDerivAt (fun t => w * (t + η)) w t := by
    simpa using ((hasDerivAt_id t).add_const η).const_mul w
  exact h.sin.congr_deriv (mul_comm _ _)

private lemma hasDerivAt_upCos (w η t : ℝ) :
    HasDerivAt (fun t => w * Real.cos (w * (t + η))) (-(w ^ 2 * upPhi w η t)) t := by
  have h : HasDerivAt (fun t => w * (t + η)) w t := by
    simpa using ((hasDerivAt_id t).add_const η).const_mul w
  refine (h.cos.const_mul w).congr_deriv ?_
  unfold upPhi
  ring

private lemma hasDerivAt_upPow (w η d : ℝ) {t : ℝ} (ht : 0 < upPhi w η t) :
    HasDerivAt (fun t => upPhi w η t ^ d)
      (d * upPhi w η t ^ (d - 1) * (w * Real.cos (w * (t + η)))) t := by
  refine ((hasDerivAt_upPhi w η t).rpow_const (p := d) (Or.inl ht.ne')).congr_deriv ?_
  ring

private lemma hasDerivAt_upPow' (w η d : ℝ) {t : ℝ} (ht : 0 < upPhi w η t) :
    HasDerivAt (fun t => d * upPhi w η t ^ (d - 1) * (w * Real.cos (w * (t + η))))
      (upPhi w η t ^ d * (d * (d - 1) * upLog w η t ^ 2 - d * w ^ 2)) t := by
  refine (((hasDerivAt_upPow w η (d - 1) ht).const_mul d).mul
    (hasDerivAt_upCos w η t)).congr_deriv ?_
  rw [Real.rpow_sub_one ht.ne' (d - 1), Real.rpow_sub_one ht.ne' d, upLog]
  field_simp
  ring

private lemma hasDerivAt_upLog (w η : ℝ) {t : ℝ} (ht : 0 < upPhi w η t) :
    HasDerivAt (upLog w η) (-w ^ 2 - upLog w η t ^ 2) t := by
  refine ((hasDerivAt_upCos w η t).div (hasDerivAt_upPhi w η t) ht.ne').congr_deriv ?_
  unfold upLog
  field_simp

private lemma exists_abs_bound {F : ℝ → ℝ} {lo hi : ℝ} (hF : ContinuousOn F (Icc lo hi)) :
    ∃ B, 0 ≤ B ∧ ∀ t ∈ Icc lo hi, |F t| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  exact ⟨max B 0, le_max_right _ _, fun t ht => (hB t ht).trans (le_max_left _ _)⟩

/-- Uniform second order Taylor estimate on a compact interval. -/
private lemma taylor_local {G G1 G2 : ℝ → ℝ} {lo hi δ : ℝ}
    (hG : ∀ t ∈ Icc lo hi, HasDerivAt G (G1 t) t)
    (hG1 : ∀ t ∈ Icc lo hi, HasDerivAt G1 (G2 t) t)
    (hG2 : ContinuousOn G2 (Icc lo hi)) (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ z ∈ Icc lo hi, ∀ r, z + r ∈ Icc lo hi → |r| ≤ ρ →
      G (z + r) ≤ G z + G1 z * r + (G2 z / 2 + δ) * r ^ 2 := by
  obtain ⟨ρ, hρ, h⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hG2) δ hδ
  refine ⟨ρ, hρ, fun z hz r hzr hr => ?_⟩
  have hsub : uIcc z (z + r) ⊆ Icc lo hi := (convex_Icc lo hi).ordConnected.uIcc_subset hz hzr
  have hdist : ∀ t ∈ uIcc z (z + r), |t - z| ≤ |r| := fun t ht => by
    simpa using abs_sub_left_of_mem_uIcc ht
  have h1 : ∀ t ∈ uIcc z (z + r), ‖G1 t - G1 z - G2 z * (t - z)‖ ≤ δ * |r| := by
    intro t ht
    have := (convex_uIcc z (z + r)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => G1 t - G2 z * t) (f' := fun t => G2 t - G2 z) (C := δ)
      (fun s hs => by
        have := (hG1 s (hsub hs)).sub ((hasDerivAt_id s).const_mul (G2 z))
        rw [mul_one] at this
        exact this.hasDerivWithinAt)
      (fun s hs => by
        have := h s (hsub hs) z hz (by
          rw [Real.dist_eq]; exact (hdist s hs).trans hr)
        rwa [Real.dist_eq] at this)
      left_mem_uIcc ht
    calc ‖G1 t - G1 z - G2 z * (t - z)‖
        = ‖G1 t - G2 z * t - (G1 z - G2 z * z)‖ := by congr 1; ring
      _ ≤ δ * ‖t - z‖ := this
      _ ≤ δ * |r| := mul_le_mul_of_nonneg_left (hdist t ht) hδ.le
  have h2 := (convex_uIcc z (z + r)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => G t - G1 z * (t - z) - G2 z / 2 * (t - z) ^ 2)
    (f' := fun t => G1 t - G1 z - G2 z * (t - z)) (C := δ * |r|)
    (fun s hs => by
      have hl := (hasDerivAt_id s).sub_const z
      have := ((hG s (hsub hs)).sub (hl.const_mul (G1 z))).sub ((hl.pow 2).const_mul (G2 z / 2))
      refine (this.congr_deriv ?_).hasDerivWithinAt
      simp only [id_eq]
      push_cast
      ring)
    h1 left_mem_uIcc right_mem_uIcc
  simp only [add_sub_cancel_left, sub_self, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Real.norm_eq_abs] at h2
  rw [mul_assoc, abs_mul_abs_self] at h2
  have := (abs_le.1 h2).2
  nlinarith

/-- Quadratic majorant of `G (z + r)`, nonnegative for every real `r`. -/
private lemma taylor_global {G G1 G2 : ℝ → ℝ} {lo hi c δ : ℝ}
    (hG : ∀ t ∈ Icc lo hi, HasDerivAt G (G1 t) t)
    (hG1 : ∀ t ∈ Icc lo hi, HasDerivAt G1 (G2 t) t)
    (hG2 : ContinuousOn G2 (Icc lo hi)) (hc : 0 < c) (hGc : ∀ t ∈ Icc lo hi, c ≤ G t)
    (hδ : 0 < δ) :
    ∃ ρ > 0, ∃ C ≥ 0, ∀ z ∈ Icc lo hi, ∀ r,
      0 ≤ G z + G1 z * r + (G2 z / 2 + δ) * r ^ 2 + (if ρ < |r| then C * r ^ 2 else 0) ∧
      (z + r ∈ Icc lo hi → G (z + r) ≤
        G z + G1 z * r + (G2 z / 2 + δ) * r ^ 2 + (if ρ < |r| then C * r ^ 2 else 0)) := by
  obtain ⟨B0, hB0, h0⟩ := exists_abs_bound
    (F := G) (fun t ht => (hG t ht).continuousAt.continuousWithinAt)
  obtain ⟨B1, hB1, h1⟩ := exists_abs_bound
    (F := G1) (fun t ht => (hG1 t ht).continuousAt.continuousWithinAt)
  obtain ⟨B2, hB2, h2⟩ := exists_abs_bound hG2
  obtain ⟨ρ0, hρ0, hloc⟩ := taylor_local hG hG1 hG2 hδ
  obtain ⟨B, hB, hB0', hB1', hB2'⟩ : ∃ B, 0 ≤ B ∧ B0 ≤ B ∧ B1 ≤ B ∧ B2 ≤ B :=
    ⟨B0 + B1 + B2, by positivity, by linarith, by linarith, by linarith⟩
  obtain ⟨ρ, hρ, hρρ0, hρ1, hρc⟩ : ∃ ρ, 0 < ρ ∧ ρ ≤ ρ0 ∧ ρ ≤ 1 ∧ ρ ≤ c / (2 * B + 1) :=
    ⟨min ρ0 (min 1 (c / (2 * B + 1))), lt_min hρ0 (lt_min one_pos (by positivity)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hρc' : ρ * (2 * B + 1) ≤ c := (le_div_iff₀ (by positivity)).1 hρc
  refine ⟨ρ, hρ, B * (2 / ρ ^ 2 + 1 / ρ + 1 / 2), by positivity, fun z hz r => ?_⟩
  have hz1 := abs_le.1 ((h1 z hz).trans hB1')
  have hz2 := abs_le.1 ((h2 z hz).trans hB2')
  have hlin : |G1 z * r| ≤ B * |r| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((h1 z hz).trans hB1') (abs_nonneg r)
  have hlin' := abs_le.1 hlin
  have hr2 : |r| ^ 2 = r ^ 2 := sq_abs r
  have hquad1 : -(B / 2) * r ^ 2 ≤ G2 z / 2 * r ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [hz2.1]) (sq_nonneg r)
  have hδr : 0 ≤ δ * r ^ 2 := by positivity
  split_ifs with h
  · have e1 : |r| ≤ r ^ 2 / ρ := by
      rw [le_div_iff₀ hρ, ← hr2, sq]
      exact mul_le_mul_of_nonneg_left h.le (abs_nonneg r)
    have e2 : 1 ≤ r ^ 2 / ρ ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul, ← hr2]
      exact pow_le_pow_left₀ hρ.le h.le 2
    have e3 : B * |r| ≤ B * (r ^ 2 / ρ) := mul_le_mul_of_nonneg_left e1 hB
    have e4 : B * 1 ≤ B * (r ^ 2 / ρ ^ 2) := mul_le_mul_of_nonneg_left e2 hB
    have expand : B * (2 / ρ ^ 2 + 1 / ρ + 1 / 2) * r ^ 2
        = 2 * (B * (r ^ 2 / ρ ^ 2)) + B * (r ^ 2 / ρ) + B / 2 * r ^ 2 := by ring
    have hz0 : 0 ≤ G z := hc.le.trans (hGc z hz)
    have hBr : 0 ≤ B * (r ^ 2 / ρ ^ 2) := by positivity
    rw [expand]
    refine ⟨by nlinarith [hlin'.1], fun hzr => ?_⟩
    have hz' := abs_le.1 ((h0 _ hzr).trans hB0')
    nlinarith [hlin'.1, hz'.2]
  · have hrρ : |r| ≤ ρ := not_lt.1 h
    refine ⟨?_, fun hzr => by simpa using hloc z hz r hzr (hrρ.trans hρρ0)⟩
    have e1 : B * |r| ≤ B * ρ := mul_le_mul_of_nonneg_left hrρ hB
    have e2 : r ^ 2 ≤ ρ := by
      rw [← hr2, sq]
      calc |r| * |r| ≤ ρ * 1 := mul_le_mul hrρ (hrρ.trans hρ1) (abs_nonneg r) hρ.le
        _ = ρ := mul_one ρ
    have e3 : B * r ^ 2 ≤ B * ρ := mul_le_mul_of_nonneg_left e2 hB
    nlinarith [hlin'.1, hGc z hz]

private lemma exists_lipschitz {F F' : ℝ → ℝ} {lo hi : ℝ}
    (hF : ∀ t ∈ Icc lo hi, HasDerivAt F (F' t) t) (hF' : ContinuousOn F' (Icc lo hi)) :
    ∃ B, 0 ≤ B ∧ ∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi, |F t - F s| ≤ B * |t - s| := by
  obtain ⟨B, hB, h⟩ := exists_abs_bound hF'
  refine ⟨B, hB, fun s hs t ht => ?_⟩
  exact (convex_Icc lo hi).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hF x hx).hasDerivWithinAt) h hs ht

private lemma integrable_moments {k : ℝ → ℝ} (hkm : Measurable k) (hk0 : ∀ u, 0 ≤ k u)
    (hk : Integrable k) (hk2 : Integrable fun u => u ^ 2 * k u) (m : ℝ) :
    Integrable (fun u => k u * (u - m)) ∧ Integrable (fun u => k u * (u - m) ^ 2) := by
  have h1 : Integrable fun u => u * k u := by
    refine (hk.add hk2).mono' (measurable_id.mul hkm).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    have : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
    calc ‖u * k u‖ = |u| * k u := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk0 u)]
      _ ≤ (1 + u ^ 2) * k u := mul_le_mul_of_nonneg_right this (hk0 u)
      _ = k u + u ^ 2 * k u := by ring
  constructor
  · exact (h1.sub (hk.const_mul m)).congr (ae_of_all _ fun u => by
      simp only [Pi.sub_apply]; ring)
  · exact ((hk2.sub (h1.const_mul (2 * m))).add (hk.const_mul (m ^ 2))).congr
      (ae_of_all _ fun u => by simp only [Pi.sub_apply, Pi.add_apply]; ring)

private lemma centred_moments {k : ℝ → ℝ} (hkm : Measurable k) (hk0 : ∀ u, 0 ≤ k u)
    (hk : Integrable k) (hk2 : Integrable fun u => u ^ 2 * k u) (hM : 0 < mass k) :
    (∫ u, k u * (u - (∫ v, v * k v) / mass k)) = 0 ∧
      (∫ u, k u * (u - (∫ v, v * k v) / mass k) ^ 2) = spread k := by
  set m := (∫ v, v * k v) / mass k with hm
  have h0 := integrable_moments hkm hk0 hk hk2 0
  have h1 : Integrable fun u => u * k u :=
    h0.1.congr (ae_of_all _ fun u => by ring)
  have hmM : m * mass k = ∫ v, v * k v := div_mul_cancel₀ _ hM.ne'
  constructor
  · have : (fun u => k u * (u - m)) = fun u => u * k u - m * k u := by ext u; ring
    rw [this, integral_sub h1 (hk.const_mul m), integral_const_mul,
      show ∫ u, k u = mass k from rfl, hmM, sub_self]
  · have : (fun u => k u * (u - m) ^ 2)
        = fun u => u ^ 2 * k u - 2 * m * (u * k u) + m ^ 2 * k u := by ext u; ring
    rw [this, integral_add (hk2.sub' (h1.const_mul _)) (hk.const_mul _),
      integral_sub hk2 (h1.const_mul _), integral_const_mul, integral_const_mul,
      show ∫ u, k u = mass k from rfl, spread, ← hmM]
    field_simp
    ring

private lemma tendsto_tail {k : ℝ → ℝ} (hkm : Measurable k) {m ρ : ℝ} (hρ : 0 < ρ)
    (h2 : Integrable fun u => k u * (u - m) ^ 2) :
    Tendsto (fun L => ∫ u, if ρ * L < |u - m| then k u * (u - m) ^ 2 else 0) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun L u => if ρ * L < |u - m| then k u * (u - m) ^ 2 else 0) (f := fun _ => 0)
    (fun u => ‖k u * (u - m) ^ 2‖)
    (Eventually.of_forall fun L => (Measurable.ite
      (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop)
      measurable_const).aestronglyMeasurable)
    (Eventually.of_forall fun L => ae_of_all _ fun u => by
      split_ifs
      · exact le_rfl
      · rw [norm_zero]
        exact norm_nonneg _)
    h2.norm
    (ae_of_all _ fun u => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_id.const_mul_atTop hρ).eventually_ge_atTop |u - m|] with L hL
      exact (ite_eq_right (not_lt.2 hL)).symm)
  simpa using h

/-- The integral of `k` against a test function, expanded to second order. -/
private lemma eventually_lintegral_le {k : ℝ → ℝ} (hkm : Measurable k) (hk0 : ∀ u, 0 ≤ k u)
    (hk : Integrable k) (hk2 : Integrable fun u => u ^ 2 * k u) (hM : 0 < mass k)
    {G G1 G2 τ τ' : ℝ → ℝ} {lo hi c δ σ : ℝ}
    (hG : ∀ t ∈ Icc lo hi, HasDerivAt G (G1 t) t)
    (hG1 : ∀ t ∈ Icc lo hi, HasDerivAt G1 (G2 t) t)
    (hG2 : ContinuousOn G2 (Icc lo hi)) (hc : 0 < c) (hGc : ∀ t ∈ Icc lo hi, c ≤ G t)
    (hτ : ∀ t ∈ Icc lo hi, HasDerivAt τ (τ' t) t) (hτ' : ContinuousOn τ' (Icc lo hi))
    (hσ : σ ^ 2 = 1) (hδ : 0 < δ) :
    ∀ᶠ L in atTop, ∀ z ∈ Icc lo hi, ∀ A : Set ℝ, MeasurableSet A →
      (∀ u ∈ A, z + σ * (u - (∫ v, v * k v) / mass k) / L ∈ Icc lo hi) →
      ∫⁻ u in A, ENNReal.ofReal (k u * (G (z + σ * (u - (∫ v, v * k v) / mass k) / L) *
          Real.exp (-τ (z + σ * (u - (∫ v, v * k v) / mass k) / L) / L ^ 2)))
        ≤ ENNReal.ofReal (Real.exp (-τ z / L ^ 2) *
          (G z * mass k + G2 z * spread k / (2 * L ^ 2) + δ / L ^ 2)) := by
  obtain ⟨hmom1, hmom2⟩ := centred_moments hkm hk0 hk hk2 hM
  set m := (∫ v, v * k v) / mass k with hm
  obtain ⟨hi1, hi2⟩ := integrable_moments hkm hk0 hk hk2 m
  have hS : 0 ≤ spread k := hmom2 ▸ integral_nonneg fun u => mul_nonneg (hk0 u) (sq_nonneg _)
  set S := spread k with hSdef
  obtain ⟨δ1, hδ1, hδ1S⟩ : ∃ δ1 > 0, δ1 * S ≤ δ / 3 := by
    refine ⟨δ / (3 * (S + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨ρ, hρ, C, hC, htay⟩ := taylor_global hG hG1 hG2 hc hGc hδ1
  obtain ⟨BG, hBG, hBGb⟩ := exists_abs_bound
    (F := G) (fun t ht => (hG t ht).continuousAt.continuousWithinAt)
  obtain ⟨Bτ, hBτ, hBτb⟩ := exists_abs_bound
    (F := τ) (fun t ht => (hτ t ht).continuousAt.continuousWithinAt)
  obtain ⟨Lτ, hLτ, hLτb⟩ := exists_lipschitz hτ hτ'
  set Ke := BG * Real.exp (2 * Bτ) * Lτ with hKe
  set N := ∫ u, k u * |u - m| with hN
  have hiN : Integrable fun u => k u * |u - m| :=
    hi1.norm.congr (ae_of_all _ fun u => by
      simp [abs_of_nonneg (hk0 u)])
  have htail : ∀ᶠ L in atTop,
      C * (∫ u, if ρ * L < |u - m| then k u * (u - m) ^ 2 else 0) ≤ δ / 3 := by
    have := (tendsto_tail hkm hρ hi2).const_mul C
    rw [mul_zero] at this
    exact this.eventually_le_const (by positivity)
  have hthird : ∀ᶠ L : ℝ in atTop, Ke * N / L ≤ δ / 3 :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually_le_const (by positivity)
  filter_upwards [htail, hthird, eventually_ge_atTop 1] with L htl hth hL1 z hz A hA hAJ
  have hL : 0 < L := one_pos.trans_le hL1
  set r : ℝ → ℝ := fun u => σ * (u - m) / L with hr
  set E := Real.exp (-τ z / L ^ 2) with hE
  set T := fun u => if ρ * L < |u - m| then k u * (u - m) ^ 2 else 0 with hT
  have hrabs : ∀ u, |r u| = |u - m| / L := fun u => by
    have : |σ| = 1 := by
      rcases sq_eq_one_iff.1 hσ with h | h <;> simp [h]
    simp [hr, abs_div, abs_mul, this, abs_of_pos hL]
  have hrsq : ∀ u, r u ^ 2 = (u - m) ^ 2 / L ^ 2 := fun u => by
    simp only [hr, div_pow, mul_pow, hσ, one_mul]
  have hcond : ∀ u, (ρ < |r u|) ↔ ρ * L < |u - m| := fun u => by
    rw [hrabs, lt_div_iff₀ hL]
  set h : ℝ → ℝ := fun u => G z * k u + G1 z * σ / L * (k u * (u - m))
    + (G2 z / 2 + δ1) / L ^ 2 * (k u * (u - m) ^ 2) + C / L ^ 2 * T u
    + Ke / L ^ 3 * (k u * |u - m|) with hh
  have hh_eq : ∀ u, h u = k u * (G z + G1 z * r u + (G2 z / 2 + δ1) * r u ^ 2
      + (if ρ < |r u| then C * r u ^ 2 else 0) + Ke * |r u| / L ^ 2) := fun u => by
    have e : (ρ < |r u|) = (ρ * L < |u - m|) := propext (hcond u)
    simp only [hh, hT, e]
    rw [hrsq, hrabs]
    simp only [hr]
    split_ifs <;> ring
  have hiT : Integrable T := by
    refine hi2.norm.mono' (Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      (by fun_prop) measurable_const).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    simp only [hT]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have I1 : Integrable fun u => G z * k u := hk.const_mul _
  have I2 : Integrable fun u => G1 z * σ / L * (k u * (u - m)) := hi1.const_mul _
  have I3 : Integrable fun u => (G2 z / 2 + δ1) / L ^ 2 * (k u * (u - m) ^ 2) := hi2.const_mul _
  have I4 : Integrable fun u => C / L ^ 2 * T u := hiT.const_mul _
  have I5 : Integrable fun u => Ke / L ^ 3 * (k u * |u - m|) := hiN.const_mul _
  have hih : Integrable h := (((I1.add I2).add I3).add I4).add I5
  have hKe0 : 0 ≤ Ke := by positivity
  have hh0 : ∀ u, 0 ≤ h u := fun u => by
    rw [hh_eq]
    refine mul_nonneg (hk0 u) (add_nonneg (htay z hz (r u)).1 ?_)
    positivity
  have hint : ∫ u, h u = G z * mass k + (G2 z / 2 + δ1) / L ^ 2 * S
      + C / L ^ 2 * (∫ u, T u) + Ke / L ^ 3 * N := by
    simp only [hh]
    rw [integral_add (((I1.fun_add I2).fun_add I3).fun_add I4) I5,
      integral_add ((I1.fun_add I2).fun_add I3) I4, integral_add (I1.fun_add I2) I3,
      integral_add I1 I2]
    simp only [integral_const_mul]
    rw [hmom1, hmom2, mul_zero, add_zero, show ∫ u, k u = mass k from rfl, ← hN]
  have hbound : ∫ u, h u ≤ G z * mass k + G2 z * S / (2 * L ^ 2) + δ / L ^ 2 := by
    have e : G z * mass k + (G2 z / 2 + δ1) / L ^ 2 * S + C / L ^ 2 * (∫ u, T u)
        + Ke / L ^ 3 * N = G z * mass k + G2 z * S / (2 * L ^ 2)
          + (δ1 * S + C * (∫ u, T u) + Ke * N / L) / L ^ 2 := by
      field_simp
      ring
    rw [hint, e]
    gcongr
    linarith [show C * (∫ u, T u) ≤ δ / 3 from htl]
  have hpt : ∀ u ∈ A, k u * (G (z + r u) * Real.exp (-τ (z + r u) / L ^ 2)) ≤ E * h u := by
    intro u hu
    have hzr : z + r u ∈ Icc lo hi := hAJ u hu
    set t := (τ z - τ (z + r u)) / L ^ 2 with ht
    have hexp : Real.exp (-τ (z + r u) / L ^ 2) = E * Real.exp t := by
      rw [hE, ← Real.exp_add, ht]; congr 1; ring
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    have htabs : |t| = |τ z - τ (z + r u)| / L ^ 2 := by
      rw [ht, abs_div, abs_of_pos (by positivity : 0 < L ^ 2)]
    have ht1 : |t| ≤ 2 * Bτ := by
      rw [htabs]
      refine (div_le_self (abs_nonneg _) hL2).trans ((abs_sub _ _).trans ?_)
      linarith [hBτb z hz, hBτb _ hzr]
    have ht2 : |t| ≤ Lτ * |r u| / L ^ 2 := by
      rw [htabs]
      gcongr
      have := hLτb _ hzr z hz
      rwa [sub_add_cancel_left, abs_neg] at this
    have het : Real.exp t ≤ 1 + |t| * Real.exp (2 * Bτ) := by
      have h1 : Real.exp t - 1 ≤ t * Real.exp t := by
        have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
        linarith
      have h2 : t * Real.exp t ≤ |t| * Real.exp (2 * Bτ) :=
        mul_le_mul (le_abs_self t) (Real.exp_le_exp.2 ((le_abs_self t).trans ht1))
          (Real.exp_pos t).le (abs_nonneg t)
      linarith
    have hGz : 0 ≤ G (z + r u) := hc.le.trans (hGc _ hzr)
    have hGB : G (z + r u) ≤ BG := (le_abs_self _).trans (hBGb _ hzr)
    have hmain : G (z + r u) * Real.exp t ≤ G z + G1 z * r u + (G2 z / 2 + δ1) * r u ^ 2
        + (if ρ < |r u| then C * r u ^ 2 else 0) + Ke * |r u| / L ^ 2 := by
      have hcorr : G (z + r u) * (|t| * Real.exp (2 * Bτ)) ≤ Ke * |r u| / L ^ 2 := by
        calc G (z + r u) * (|t| * Real.exp (2 * Bτ))
            ≤ BG * (Lτ * |r u| / L ^ 2 * Real.exp (2 * Bτ)) :=
              mul_le_mul hGB (mul_le_mul_of_nonneg_right ht2 (Real.exp_pos _).le)
                (by positivity) hBG
          _ = Ke * |r u| / L ^ 2 := by rw [hKe]; ring
      calc G (z + r u) * Real.exp t
          ≤ G (z + r u) * (1 + |t| * Real.exp (2 * Bτ)) := mul_le_mul_of_nonneg_left het hGz
        _ = G (z + r u) + G (z + r u) * (|t| * Real.exp (2 * Bτ)) := by ring
        _ ≤ _ := add_le_add ((htay z hz (r u)).2 hzr) hcorr
    calc k u * (G (z + r u) * Real.exp (-τ (z + r u) / L ^ 2))
        = E * (k u * (G (z + r u) * Real.exp t)) := by rw [hexp]; ring
      _ ≤ E * h u := by
        rw [hh_eq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmain (hk0 u))
          (Real.exp_pos _).le
  calc ∫⁻ u in A, ENNReal.ofReal (k u * (G (z + r u) * Real.exp (-τ (z + r u) / L ^ 2)))
      ≤ ∫⁻ u in A, ENNReal.ofReal (E * h u) :=
        setLIntegral_mono' hA fun u hu => ENNReal.ofReal_le_ofReal (hpt u hu)
    _ ≤ ∫⁻ u, ENNReal.ofReal (E * h u) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ u, E * h u) :=
        (ofReal_integral_eq_lintegral_ofReal (hih.const_mul E)
          (ae_of_all _ fun u => mul_nonneg (Real.exp_pos _).le (hh0 u))).symm
    _ ≤ _ := by
        rw [integral_const_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le)

/-- The test function `Φ^d exp(-τ_d / L²)` in the rescaled variable. -/
private noncomputable def upTest (w η c0 d L t : ℝ) : ℝ :=
  upPhi w η t ^ d * Real.exp (-(d * (d - 1) * c0 * upLog w η t ^ 2) / L ^ 2)

private lemma measurable_upTest (w η c0 d L : ℝ) : Measurable (upTest w η c0 d L) := by
  unfold upTest upLog upPhi
  fun_prop

private lemma upTest_pos {w η c0 d L t : ℝ} (ht : 0 < upPhi w η t) : 0 < upTest w η c0 d L t :=
  mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)

private lemma upTest_rpow {w η c0 d e s L t : ℝ} (ht : 0 < upPhi w η t) (hds : d * s = e)
    (hde : d + e = 2) :
    upTest w η c0 d L t ^ s
      = upPhi w η t ^ e * Real.exp (e * (e - 1) * c0 * upLog w η t ^ 2 / L ^ 2) := by
  unfold upTest
  rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le, ← Real.rpow_mul ht.le,
    ← Real.exp_mul, hds]
  congr 2
  have hd : d - 1 = 1 - e := by linarith
  have h : ∀ X : ℝ, -(d * (d - 1) * c0 * X) / L ^ 2 * s = -(d * s * (d - 1) * c0 * X) / L ^ 2 :=
    fun X => by ring
  rw [h, hds, hd]
  ring

/-- Both Schur inequalities, in the rescaled variable. -/
private lemma eventually_test {k : ℝ → ℝ} (hkm : Measurable k) (hk0 : ∀ u, 0 ≤ k u)
    (hk : Integrable k) (hk2 : Integrable fun u => u ^ 2 * k u) (hM : 0 < mass k)
    {w η d σ δ : ℝ} (hpos : ∀ t ∈ Icc (-(η / 2)) (1 + η / 2), 0 < upPhi w η t)
    (hσ : σ ^ 2 = 1) (hδ : 0 < δ) :
    ∀ᶠ L in atTop, ∀ z ∈ Icc (-(η / 2)) (1 + η / 2), ∀ A : Set ℝ, MeasurableSet A →
      (∀ u ∈ A, z + σ * (u - (∫ v, v * k v) / mass k) / L ∈ Icc (-(η / 2)) (1 + η / 2)) →
      ∫⁻ u in A, ENNReal.ofReal (k u * upTest w η (spread k / (4 * mass k)) d L
          (z + σ * (u - (∫ v, v * k v) / mass k) / L))
        ≤ ENNReal.ofReal ((mass k + (-(d * w ^ 2 * spread k / 2) + δ) / L ^ 2) *
          (upPhi w η z ^ d *
            Real.exp (d * (d - 1) * (spread k / (4 * mass k)) * upLog w η z ^ 2 / L ^ 2))) := by
  set J := Icc (-(η / 2)) (1 + η / 2) with hJ
  set S := spread k with hS
  set M := mass k with hMdef
  set c0 := S / (4 * M) with hc0
  have hcont : ContinuousOn (upPhi w η) J := fun t _ =>
    (hasDerivAt_upPhi w η t).continuousAt.continuousWithinAt
  have hlog : ContinuousOn (upLog w η) J := fun t ht =>
    (hasDerivAt_upLog w η (hpos t ht)).continuousAt.continuousWithinAt
  have hpow : ContinuousOn (fun t => upPhi w η t ^ d) J :=
    hcont.rpow_const fun t ht => Or.inl (hpos t ht).ne'
  obtain ⟨c, hc, hcb⟩ : ∃ c, 0 < c ∧ ∀ t ∈ J, c ≤ upPhi w η t ^ d :=
    isCompact_Icc.exists_forall_le' hpow fun t ht => Real.rpow_pos_of_pos (hpos t ht) _
  set τ := fun t => d * (d - 1) * c0 * upLog w η t ^ 2 with hτdef
  have hτcont : ContinuousOn τ J := continuousOn_const.mul (hlog.pow 2)
  obtain ⟨Bτ, hBτ, hBτb⟩ := exists_abs_bound hτcont
  set R := -(d * w ^ 2 * S / 2) + δ with hR
  have hsmall : ∀ᶠ L : ℝ in atTop, |R| * (2 * Bτ) / L ^ 2 ≤ δ / 2 :=
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).eventually_le_const
      (by positivity)
  have hαpos : ∀ᶠ L : ℝ in atTop, 0 ≤ M + R / L ^ 2 := by
    have : Tendsto (fun L : ℝ => M + R / L ^ 2) atTop (𝓝 (M + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
    rw [add_zero] at this
    exact this.eventually_const_le hM
  have hcore := eventually_lintegral_le hkm hk0 hk hk2 hM
    (G := fun t => upPhi w η t ^ d)
    (G1 := fun t => d * upPhi w η t ^ (d - 1) * (w * Real.cos (w * (t + η))))
    (G2 := fun t => upPhi w η t ^ d * (d * (d - 1) * upLog w η t ^ 2 - d * w ^ 2))
    (τ := τ)
    (τ' := fun t => d * (d - 1) * c0 * (2 * upLog w η t * (-w ^ 2 - upLog w η t ^ 2)))
    (δ := c * δ / 2) (σ := σ) (lo := -(η / 2)) (hi := 1 + η / 2)
    (fun t ht => hasDerivAt_upPow w η d (hpos t ht))
    (fun t ht => hasDerivAt_upPow' w η d (hpos t ht))
    (hpow.mul ((continuousOn_const.mul (hlog.pow 2)).sub continuousOn_const)) hc hcb
    (fun t ht => by
      refine (((hasDerivAt_upLog w η (hpos t ht)).pow 2).const_mul
        (d * (d - 1) * c0)).congr_deriv ?_
      push_cast
      ring)
    (continuousOn_const.mul ((continuousOn_const.mul hlog).mul
      (continuousOn_const.sub (hlog.pow 2)))) hσ (by positivity)
  filter_upwards [hcore, hsmall, hαpos] with L hL hsm hα z hz A hA hAJ
  refine (hL z hz A hA hAJ).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← hMdef, ← hS]
  set F := upPhi w η z ^ d with hF
  set X := τ z with hX
  have hτz : d * (d - 1) * c0 * upLog w η z ^ 2 = X := rfl
  rw [hτz]
  have hFc : c ≤ F := hcb z hz
  have hF0 : 0 < F := hc.trans_le hFc
  have hsplit : Real.exp (X / L ^ 2) = Real.exp (-X / L ^ 2) * Real.exp (2 * X / L ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : (M + R / L ^ 2) * (1 + 2 * X / L ^ 2) ≤ (M + R / L ^ 2) * Real.exp (2 * X / L ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * X / L ^ 2)]) hα
  have h3 : -(δ / 2) ≤ R * (2 * X) / L ^ 2 := by
    have : |R * (2 * X) / L ^ 2| ≤ |R| * (2 * Bτ) / L ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg L)]
      gcongr
      exact hBτb z hz
    exact (abs_le.1 (this.trans hsm)).1
  have hXM : 2 * X * M = d * (d - 1) * upLog w η z ^ 2 * S / 2 := by
    rw [← hτz, hc0]; field_simp; ring
  have h4 : c * δ / 2 / F ≤ δ / 2 := by
    rw [div_le_iff₀ hF0]
    nlinarith [mul_le_mul_of_nonneg_right hFc hδ.le]
  have h5 : M + (S / 2 * (d * (d - 1) * upLog w η z ^ 2 - d * w ^ 2) + c * δ / 2 / F) / L ^ 2
      ≤ (M + R / L ^ 2) * Real.exp (2 * X / L ^ 2) := by
    refine le_trans ?_ h2
    have e : (M + R / L ^ 2) * (1 + 2 * X / L ^ 2)
        = M + (R + 2 * X * M + R * (2 * X) / L ^ 2) / L ^ 2 := by ring
    rw [e, hXM]
    refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (sq_nonneg L))
    rw [hR] at h3 ⊢
    linarith
  calc Real.exp (-X / L ^ 2) * (F * M
          + F * (d * (d - 1) * upLog w η z ^ 2 - d * w ^ 2) * S / (2 * L ^ 2)
          + c * δ / 2 / L ^ 2)
      = F * Real.exp (-X / L ^ 2) * (M + (S / 2 * (d * (d - 1) * upLog w η z ^ 2 - d * w ^ 2)
          + c * δ / 2 / F) / L ^ 2) := by
        field_simp
        ring
    _ ≤ F * Real.exp (-X / L ^ 2) * ((M + R / L ^ 2) * Real.exp (2 * X / L ^ 2)) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = (M + R / L ^ 2) * (F * Real.exp (X / L ^ 2)) := by rw [hsplit]; ring

/-- Upper bound: the norm on `L_p(0, L)` is at most `M - (2 π² S / (p q) - ε) / L²`
for all large `L`. -/
theorem eventually_convNorm_le {p q : ℝ} {k : ℝ → ℝ} (hpq : p.HolderConjugate q)
    (hkm : Measurable k) (hk0 : ∀ u, 0 ≤ k u) (hk : Integrable k)
    (hk2 : Integrable fun u => u ^ 2 * k u) (hM : 0 < mass k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, convNorm p k L ≤
      ENNReal.ofReal (mass k - (2 * Real.pi ^ 2 / (p * q) * spread k - ε) / L ^ 2) := by
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  have hpq1 : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
  have hmul : p + q = p * q := by
    have := hpq1
    field_simp at this
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a = 2 / p := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 2 / q := ⟨_, rfl⟩
  have hab : a + b = 2 := by
    rw [ha, hb, div_eq_mul_inv, div_eq_mul_inv, ← mul_add, hpq1, mul_one]
  have haq : b * (q - 1) = a := by
    rw [ha, hb]; field_simp; linarith
  have hbp : a * (p - 1) = b := by
    rw [ha, hb]; field_simp; linarith
  set S := spread k with hS
  obtain ⟨η, hηε, hη⟩ : ∃ η : ℝ,
      2 * Real.pi ^ 2 / (p * q) * S - ε / 2 ≤
        2 * (Real.pi / (1 + 2 * η)) ^ 2 / (p * q) * S ∧ 0 < η := by
    have hc : ContinuousAt
        (fun η : ℝ => 2 * (Real.pi / (1 + 2 * η)) ^ 2 / (p * q) * S) 0 := by
      fun_prop (disch := norm_num)
    have h0 := hc.tendsto.eventually_const_le
      (u := 2 * Real.pi ^ 2 / (p * q) * S - ε / 2) (by norm_num; linarith)
    exact ((h0.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  set w := Real.pi / (1 + 2 * η) with hw
  have hw0 : 0 < w := by positivity
  have hwη : w * (1 + 2 * η) = Real.pi := by rw [hw]; field_simp
  have hpos : ∀ t ∈ Icc (-(η / 2)) (1 + η / 2), 0 < upPhi w η t := by
    intro t ht
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hw0 (by linarith [ht.1])) ?_
    rw [← hwη]
    exact mul_lt_mul_of_pos_left (by linarith [ht.2]) hw0
  set m := (∫ v, v * k v) / mass k with hm
  set c0 := S / (4 * mass k) with hc0
  have hA := eventually_test hkm hk0 hk hk2 hM (d := a) (σ := -1) (δ := ε / 2) hpos
    (by norm_num) (by positivity)
  have hB := eventually_test hkm hk0 hk hk2 hM (d := b) (σ := 1) (δ := ε / 2) hpos
    (by norm_num) (by positivity)
  have hposM : ∀ R : ℝ, ∀ᶠ L : ℝ in atTop, 0 < mass k + R / L ^ 2 := by
    intro R
    have : Tendsto (fun L : ℝ => mass k + R / L ^ 2) atTop (𝓝 (mass k + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
    rw [add_zero] at this
    exact this.eventually_const_lt hM
  filter_upwards [hA, hB, hposM (-(a * w ^ 2 * S / 2) + ε / 2),
    hposM (-(b * w ^ 2 * S / 2) + ε / 2), eventually_gt_atTop 0,
    eventually_ge_atTop (|m| / (η / 2))] with L hA hB hα hβ hL hLm
  have hmL : |m / L| ≤ η / 2 := by
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL, mul_comm]
    exact (div_le_iff₀ (by positivity)).1 hLm
  have hmL' := abs_le.1 hmL
  have hunit : ∀ y ∈ Ioo 0 L, y / L ∈ Ioo (0 : ℝ) 1 := fun y hy =>
    ⟨div_pos hy.1 hL, (div_lt_one hL).2 hy.2⟩
  have hyJ : ∀ y ∈ Ioo 0 L, y / L ∈ Icc (-(η / 2)) (1 + η / 2) := fun y hy =>
    ⟨by linarith [(hunit y hy).1], by linarith [(hunit y hy).2]⟩
  have hxJ : ∀ x ∈ Ioo 0 L, (x - m) / L ∈ Icc (-(η / 2)) (1 + η / 2) := fun x hx => by
    rw [sub_div]
    exact ⟨by linarith [(hunit x hx).1, hmL'.2], by linarith [(hunit x hx).2, hmL'.1]⟩
  set α := mass k + (-(a * w ^ 2 * S / 2) + ε / 2) / L ^ 2 with hαdef
  set β := mass k + (-(b * w ^ 2 * S / 2) + ε / 2) / L ^ 2 with hβdef
  have hSchur : convNorm p k L ≤ ENNReal.ofReal (α ^ (1 / q) * β ^ (1 / p)) := by
    refine opNorm_le_of_schur (f₀ := fun y => upTest w η c0 a L (y / L))
      (g₀ := fun x => upTest w η c0 b L ((x - m) / L)) hpq measurableSet_Ioo
      (show Measurable (Function.uncurry fun x y : ℝ => k (x - y)) from
        hkm.comp (measurable_fst.sub measurable_snd))
      ((measurable_upTest w η c0 a L).comp (measurable_id.div_const L))
      ((measurable_upTest w η c0 b L).comp ((measurable_id.sub_const m).div_const L))
      (fun y hy => upTest_pos (hpos _ (hyJ y hy)))
      (fun x hx => upTest_pos (hpos _ (hxJ x hx))) hα hβ (fun x hx => ?_) (fun y hy => ?_)
    · have hz := hxJ x hx
      rw [upTest_rpow (e := a) (hpos _ hz) haq (by linarith)]
      have harg : ∀ u, (x - m) / L + -1 * (u - m) / L = (x - u) / L := fun u => by ring
      set Au := (fun u => x - u) ⁻¹' Ioo 0 L with hAu
      have hAm : MeasurableSet Au := measurableSet_Ioo.preimage (measurable_id.const_sub x)
      have key := hA _ hz Au hAm (fun u hu => by rw [harg]; exact hyJ _ hu)
      simp only [← hm, harg] at key
      refine le_of_eq_of_le ?_ key
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator hAm,
        ← lintegral_sub_left_eq_self _ x]
      refine lintegral_congr fun u => ?_
      by_cases hu : x - u ∈ Ioo 0 L
      · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ Au from hu), sub_sub_cancel,
          ENNReal.ofReal_mul (hk0 u)]
      · rw [indicator_of_notMem hu, indicator_of_notMem (show u ∉ Au from hu)]
    · have hz := hyJ y hy
      rw [upTest_rpow (e := b) (hpos _ hz) hbp hab]
      have harg : ∀ u, y / L + 1 * (u - m) / L = (u + y - m) / L := fun u => by ring
      set Au := (fun u => u + y) ⁻¹' Ioo 0 L with hAu
      have hAm : MeasurableSet Au := measurableSet_Ioo.preimage (measurable_id.add_const y)
      have key := hB _ hz Au hAm (fun u hu => by rw [harg]; exact hxJ _ hu)
      simp only [← hm, harg] at key
      refine le_of_eq_of_le ?_ key
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator hAm,
        ← lintegral_add_right_eq_self _ y]
      refine lintegral_congr fun u => ?_
      by_cases hu : u + y ∈ Ioo 0 L
      · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ Au from hu), add_sub_cancel_right,
          ENNReal.ofReal_mul (hk0 u)]
      · rw [indicator_of_notMem hu, indicator_of_notMem (show u ∉ Au from hu)]
  refine hSchur.trans (ENNReal.ofReal_le_ofReal ?_)
  have hamgm : α ^ (1 / q) * β ^ (1 / p) ≤ 1 / q * α + 1 / p * β :=
    Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity) hα.le hβ.le
      (by rw [one_div, one_div, add_comm, hpq1])
  have hsum : 1 / q * α + 1 / p * β
      = mass k - (2 * w ^ 2 / (p * q) * S - ε / 2) / L ^ 2 := by
    have hq' : q⁻¹ = 1 - p⁻¹ := by linarith
    have hcoef : a / q + b / p = 4 / (p * q) := by
      rw [ha, hb]; field_simp; ring
    have e : 1 / q * α + 1 / p * β = (p⁻¹ + q⁻¹) * (mass k + ε / 2 / L ^ 2)
        - (a / q + b / p) * (w ^ 2 * S / 2) / L ^ 2 := by
      rw [hαdef, hβdef]; ring
    rw [e, hpq1, hcoef]
    ring
  refine hamgm.trans (hsum.le.trans ?_)
  gcongr mass k - ?_ / L ^ 2
  linarith

end HomogeneousSections
