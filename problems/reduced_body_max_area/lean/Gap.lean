module

public import problems.reduced_body_max_area.lean.Cut

@[expose] public section

open Real Set Filter Topology
open scoped RealInnerProductSpace

namespace ReducedBody

/-- `P` is the only support point in the direction `u t`. -/
def Single (K : Set Plane) (t : ℝ) (P : Plane) : Prop := ∀ y, Supp K t y → y = P

theorem inner_rot (v : Plane) (a t : ℝ) :
    ⟪v, u t⟫ = cos (t - a) * ⟪v, u a⟫ + sin (t - a) * ⟪v, u (a + π / 2)⟫ := by
  simp only [inner_u, cos_add_pi_div_two, sin_add_pi_div_two, cos_sub, sin_sub]
  linear_combination (-(v 0 * cos t) - v 1 * sin t) * sin_sq_add_cos_sq a

namespace Red
variable {K : Set Plane} (H : Red K)
include H

theorem gt_of_not {t : ℝ} (ht : ¬ Unit1 K t) : 1 < h K t + h K (t + π) :=
  lt_of_le_of_ne (H.one_le t) fun h => ht h.symm

omit H in
theorem not_pi {t : ℝ} (ht : ¬ Unit1 K t) : ¬ Unit1 K (t + π) := fun h => ht (by
  have := h.sub_pi; rwa [add_sub_cancel_right] at this)

theorem chord {t : ℝ} (ht : Unit1 K t) :
    ∃ p q, p - q = u t ∧ Supp K t p ∧ Supp K (t + π) q := by
  obtain ⟨p, hp, q, hq, he⟩ := exists_chord H.comp H.conv H.ne H.one_le t
  have h1 := le_h H.comp hp t
  have h2 := le_h H.comp hq (t + π)
  have h3 : ⟪p - q, u t⟫ = 1 := by rw [he, u_inner]; simp
  rw [inner_sub_left] at h3
  rw [u_pi, inner_neg_right] at h2
  unfold Unit1 at ht
  exact ⟨p, q, he, ⟨hp, by linarith⟩, ⟨hq, by rw [u_pi, inner_neg_right]; linarith⟩⟩

/-- After `a` there is a support point which stays for a while. -/
theorem start {a c : ℝ} (hac : a < c) (hM : ∀ t ∈ Ioo a c, ¬ Unit1 K t) :
    ∃ P, ∃ t₁ ∈ Ioo a c, Supp K a P ∧ Supp K t₁ P := by
  by_cases hex : ∃ t ∈ Ioo a c, ∃ t₀ x, t₀ ≤ a ∧ |t₀ - t| < π ∧ Supp K t₀ x ∧ Supp K t x
  · obtain ⟨t, ht, t₀, x, h1, h2, h3, h4⟩ := hex
    refine ⟨x, t, ht, h3.between H.comp h4 h1 ht.1.le ?_, h4⟩
    have := abs_lt.mp h2; linarith
  · push Not at hex
    have hall : ∀ t ∈ Ioo a c, ∃ t₀ x, c ≤ t₀ ∧ t₀ - t < π ∧ Supp K t₀ x ∧ Supp K t x := by
      intro t ht
      obtain ⟨t₀, h1, h2, ⟨x, h3, h4⟩, -⟩ := H.cut_seq t
      have h5 : a < t₀ := by
        by_contra hcon; push Not at hcon; exact hex t ht t₀ x hcon h1 h3 h4
      have h6 : c ≤ t₀ := by
        by_contra hcon; push Not at hcon; exact hM t₀ ⟨h5, hcon⟩ h2
      exact ⟨t₀, x, h6, (abs_lt.mp h1).2, h3, h4⟩
    have hm : (a + c) / 2 ∈ Ioo a c := ⟨by linarith, by linarith⟩
    obtain ⟨-, x₁, -, -, -, hx₁⟩ := hall _ hm
    have hcl : ∀ t ∈ Ioo a ((a + c) / 2), Supp K t x₁ := by
      intro t ht
      obtain ⟨t₀, x, h1, h2, h3, h4⟩ := hall t ⟨ht.1, ht.2.trans hm.2⟩
      have := h4.unique H.comp h3 ht.2 (by linarith [hm.2]) h2 hx₁
      rw [this]; exact h4
    refine ⟨x₁, _, hm, ⟨hx₁.1, ?_⟩, hx₁⟩
    have hc := continuous_h H.comp H.ne
    have hcont1 : Tendsto (fun t => ⟪x₁, u t⟫) (𝓝[>] a) (𝓝 ⟪x₁, u a⟫) :=
      ((continuous_const.inner continuous_u).tendsto a).mono_left nhdsWithin_le_nhds
    have hcont2 : Tendsto (h K) (𝓝[>] a) (𝓝 (h K a)) := (hc.tendsto a).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (hcont1.congr' ?_) hcont2
    filter_upwards [Ioo_mem_nhdsGT hm.1] with t ht using (hcl t ht).2

theorem not_single_single {a c : ℝ} (hac : a < c) (hc : c ≤ a + π) (hU : Unit1 K a)
    (hM : ∀ t ∈ Ioo a c, ¬ Unit1 K t) {P Q : Plane} (hP : Single K a P)
    (hQ : Single K (a + π) Q) : False := by
  obtain ⟨P', t₁, ht₁, hP1, hP2⟩ := H.start hac hM
  obtain ⟨Q', t₂, ht₂, hQ1, hQ2⟩ := H.start (a := a + π) (c := c + π) (by linarith) (by
    intro t ht
    have := hM (t - π) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact fun h => this h.sub_pi)
  obtain ⟨p, q, he, hp, hq⟩ := H.chord hU
  have e1 : p = P' := (hP _ hp).trans (hP _ hP1).symm
  have e2 : q = Q' := (hQ _ hq).trans (hQ _ hQ1).symm
  subst e1 e2
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t, a < t ∧ t ≤ t₁ ∧ t + π ≤ t₂ :=
    ⟨min t₁ (t₂ - π), lt_min ht₁.1 (by linarith [ht₂.1]), min_le_left _ _,
      by linarith [min_le_right t₁ (t₂ - π)]⟩
  have s1 := hp.between H.comp hP2 ht0.le ht1 (by linarith [ht₁.2])
  have s2 := hq.between H.comp hQ2 (by linarith) ht2 (by linarith [ht₂.2])
  have h1 := H.one_le t
  rw [← s1.2, ← s2.2, u_pi, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left, he, u_inner] at h1
  have h2 : cos (a - t) < 1 := by
    rw [← cos_neg, neg_sub, ← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [ht₁.2]) (by linarith)
  linarith

/-- Support points in directions near `a + π` are far from the cap at `P`. -/
theorem opposite {a f : ℝ} (hU : Unit1 K a) {P : Plane} (hPa : Supp K a P)
    (hPf : Supp K f P) (hS : Single K f P) :
    ∃ δ > 0, ∃ η > 0, ∀ t, |t - a| < η → ∀ y, Supp K (t + π) y → ⟪y, u f⟫ ≤ h K f - δ := by
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ x ∈ K, ⟪x, u a⟫ ≤ h K a - 1 / 2 → ⟪x, u f⟫ ≤ h K f - δ := by
    have hcS : IsCompact (cut K a (1 / 2)) := isCompact_cut H.comp _ _
    have hneS : (cut K a (1 / 2)).Nonempty := by
      obtain ⟨y, hy, hy'⟩ := H.cut_far a
      exact ⟨y, hy, by simp only [mem_ofPred_eq]; linarith⟩
    obtain ⟨x, hx, hxe⟩ := exists_h hcS hneS f
    have h1 : ⟪x, u f⟫ < h K f := by
      refine lt_of_le_of_ne (le_h H.comp hx.1 f) fun he => ?_
      have := hS x ⟨hx.1, he⟩
      subst this
      have := hx.2; simp only [mem_ofPred_eq] at this
      rw [hPa.2] at this; linarith
    refine ⟨h K f - ⟪x, u f⟫, by linarith, fun z hz hz' => ?_⟩
    have := le_h hcS (x := z) ⟨hz, hz'⟩ f
    linarith
  obtain ⟨R, hR0, hR⟩ := exists_bound H.comp
  have hc := continuous_h H.comp H.ne
  have c1 : ContinuousAt (fun t => h K (t + π)) a := by fun_prop
  have c2 : ContinuousAt (fun t => R * ‖u (t + π) - u (a + π)‖) a := by
    have := continuous_u; fun_prop
  obtain ⟨η₁, hη₁, h1⟩ := Metric.continuousAt_iff.mp c1 (1 / 4) (by norm_num)
  obtain ⟨η₂, hη₂, h2⟩ := Metric.continuousAt_iff.mp c2 (1 / 4) (by norm_num)
  refine ⟨δ, hδ, min η₁ η₂, lt_min hη₁ hη₂, fun t ht y hy => hδ' y hy.1 ?_⟩
  have h3 := h1 (x := t) (by rw [Real.dist_eq]; exact ht.trans_le (min_le_left _ _))
  have h4 := h2 (x := t) (by rw [Real.dist_eq]; exact ht.trans_le (min_le_right _ _))
  rw [Real.dist_eq, abs_lt] at h3 h4
  simp only [sub_self, norm_zero, mul_zero, sub_zero] at h4
  have h5 : ⟪y, u (t + π) - u (a + π)⟫ ≤ ‖y‖ * ‖u (t + π) - u (a + π)‖ := real_inner_le_norm _ _
  have h6 : ‖y‖ * ‖u (t + π) - u (a + π)‖ ≤ R * ‖u (t + π) - u (a + π)‖ := by
    gcongr; exact hR y hy.1
  rw [inner_sub_right, hy.2, u_pi a, inner_neg_right] at h5
  unfold Unit1 at hU
  rw [u_pi a] at h6 h4
  linarith [h3.1, h4.2]

set_option maxHeartbeats 600000 in
/-- If the face in the direction `a` is an edge ending at `P`, small cuts at `P` do not reduce the
width in directions near `a`. -/
theorem quant {a f : ℝ} (haf : a < f) (hf : f ≤ a + π / 2) (hU : Unit1 K a)
    (hM : ∀ t ∈ Ioo a f, ¬ Unit1 K t) {P A : Plane} (hPa : Supp K a P) (hPf : Supp K f P)
    (hS : Single K f P) (hA : Supp K a A) (hAP : A ≠ P) :
    ∃ η > 0, ∃ e₀ > 0, ∀ e, 0 < e → e < e₀ → ∀ t, |t - a| < η →
      1 ≤ h (cut K f e) t + h (cut K f e) (t + π) := by
  have hpi := pi_pos
  obtain ⟨Q, t₂, ht₂, hQ1, hQ2⟩ := H.start (a := a + π) (c := f + π) (by linarith) (by
    intro t ht
    have := hM (t - π) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact fun h => this h.sub_pi)
  obtain ⟨t₁, rfl⟩ : ∃ t₁, t₂ = t₁ + π := ⟨t₂ - π, by ring⟩
  have ht1 : a < t₁ := by linarith [ht₂.1]
  have ht1' : t₁ < f := by linarith [ht₂.2]
  obtain ⟨δ, hδ, η₁, hη₁, hopp⟩ := H.opposite hU hPa hPf hS
  -- the slope of the width
  have hv1 : ⟪P - Q, u a⟫ = 1 := by
    have h1 := hPa.2; have h2 := hQ1.2
    rw [u_pi, inner_neg_right] at h2
    unfold Unit1 at hU; rw [inner_sub_left]; linarith
  set τ := ⟪P - Q, u (a + π / 2)⟫ with hτdef
  have hwt : ∀ t, a ≤ t → t ≤ t₁ → ⟪P, u t⟫ = h K t ∧ -⟪Q, u t⟫ = h K (t + π) := by
    intro t h1 h2
    refine ⟨(hPa.between H.comp hPf h1 (by linarith) (by linarith)).2, ?_⟩
    have := (hQ1.between H.comp hQ2 (t := t + π) (by linarith) (by linarith) (by linarith)).2
    rwa [u_pi, inner_neg_right] at this
  have hτ : 0 < τ := by
    have h1 := H.gt_of_not (hM t₁ ⟨ht1, ht1'⟩)
    obtain ⟨h2, h3⟩ := hwt t₁ ht1.le le_rfl
    have h4 := inner_rot (P - Q) a t₁
    rw [hv1, ← hτdef, inner_sub_left] at h4
    have h5 := cos_le_one (t₁ - a)
    have h6 : 0 < sin (t₁ - a) := sin_pos' (by linarith) (by linarith)
    by_contra hcon
    push Not at hcon
    nlinarith
  -- the edge
  have hl0 : ⟪P - A, u a⟫ = 0 := by rw [inner_sub_left, hPa.2, hA.2, sub_self]
  set l := ⟪P - A, u (a + π / 2)⟫ with hldef
  have hsf : 0 < sin (f - a) := sin_pos' (by linarith) (by linarith)
  have hcf : 0 ≤ cos (f - a) := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have hPA : ⟪A, u f⟫ = h K f - l * sin (f - a) := by
    have h4 := inner_rot (P - A) a f
    rw [hl0, ← hldef, inner_sub_left, hPf.2] at h4; linarith
  have hl : 0 < l := by
    have h1 : ⟪A, u f⟫ < h K f :=
      lt_of_le_of_ne (le_h H.comp hA.1 f) fun he => hAP (hS A ⟨hA.1, he⟩)
    by_contra hcon
    push Not at hcon
    nlinarith
  refine ⟨min (min η₁ (t₁ - a)) (min (τ / 2) (π / 2)), ?_, min δ (min (l * sin (f - a)) (τ / 2 * sin (f - a))), ?_, ?_⟩
  · have : 0 < t₁ - a := by linarith
    positivity
  · positivity
  intro e he he₀ t ht
  obtain ⟨ht', ht''⟩ := lt_min_iff.mp ht
  obtain ⟨hη1, hη2⟩ := lt_min_iff.mp ht'
  obtain ⟨hη3, hη4⟩ := lt_min_iff.mp ht''
  obtain ⟨he1, he'⟩ := lt_min_iff.mp he₀
  obtain ⟨he2, he3⟩ := lt_min_iff.mp he'
  have hcC := isCompact_cut H.comp f e
  -- the opposite side is not affected
  have hop : h K (t + π) ≤ h (cut K f e) (t + π) := by
    obtain ⟨y, hy, hye⟩ := exists_h H.comp H.ne (t + π)
    have h1 := hopp t hη1 y ⟨hy, hye⟩
    rw [← hye]
    exact le_h hcC ⟨hy, by simp only [mem_ofPred_eq]; linarith⟩ _
  rcases le_or_gt a t with hat | hta
  · rw [abs_of_nonneg (by linarith)] at hη2 hη3 hη4
    set x := t - a with hx
    have hx0 : 0 ≤ x := by linarith
    have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith)
    set s := e / (l * sin (f - a)) with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s ≤ 1 := (div_le_one (by positivity)).mpr he2.le
    have hse : s * (l * sin (f - a)) = e := by rw [hs]; field_simp
    have hmem : (1 - s) • P + s • A ∈ cut K f e := by
      refine ⟨H.conv hPa.1 hA.1 (by linarith) hs0.le (by ring), ?_⟩
      simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left]
      rw [hPf.2, hPA]; nlinarith
    have h1 := le_h hcC hmem t
    simp only [inner_add_left, real_inner_smul_left] at h1
    obtain ⟨h2, h3⟩ := hwt t hat (by linarith)
    have h4 := inner_rot (P - A) a t
    rw [hl0, ← hldef, inner_sub_left] at h4
    have h5 := inner_rot (P - Q) a t
    rw [hv1, ← hτdef, inner_sub_left] at h5
    have h6 : s * l ≤ τ / 2 := by
      have : s * l * sin (f - a) ≤ τ / 2 * sin (f - a) := by nlinarith
      exact le_of_mul_le_mul_right this hsf
    have h7 : 1 - cos x ≤ τ / 2 * sin x := by
      have h8 := one_sub_sq_div_two_le_cos (x := x)
      have h9 := mul_le_sin hx0 (by linarith)
      have h10 : 1 / 2 * x ≤ 2 / π * x := by
        gcongr ?_ * x
        rw [div_le_div_iff₀ (by norm_num) hpi]; linarith [pi_lt_four]
      nlinarith
    have h11 : s * l * sin x ≤ τ / 2 * sin x := by gcongr
    have e1 : (1 - s) * ⟪P, u t⟫ + s * ⟪A, u t⟫ = ⟪P, u t⟫ - s * l * sin x := by
      linear_combination (-s) * h4
    rw [e1] at h1
    linarith
  · have hu : h K t ≤ h (cut K f e) t := by
      obtain ⟨y, hy, hye⟩ := exists_h H.comp H.ne t
      rw [← hye]
      refine le_h hcC ⟨hy, ?_⟩ _
      simp only [mem_ofPred_eq]
      rw [abs_of_neg (by linarith)] at hη4
      have h1 := inner_rot (y - A) a t
      have h2 := inner_rot (y - A) a f
      have h3 : ⟪y - A, u a⟫ ≤ 0 := by
        rw [inner_sub_left, hA.2]; linarith [le_h H.comp hy a]
      have h4 : 0 ≤ ⟪y - A, u t⟫ := by
        rw [inner_sub_left, hye]; linarith [le_h H.comp hA.1 t]
      have h5 : sin (t - a) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      have h6 : 0 ≤ cos (t - a) := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
      have h7 : ⟪y - A, u (a + π / 2)⟫ ≤ 0 := by
        by_contra hcon; push Not at hcon; nlinarith
      have h8 : ⟪y - A, u f⟫ ≤ 0 := by rw [h2]; nlinarith
      rw [inner_sub_left, hPA] at h8; linarith
    linarith [H.one_le t]

/-- Consequence for one end of an interval without directions of width one. -/
theorem single_or {a c t₁ : ℝ} (hc : c ≤ a + π) (hU : Unit1 K a)
    (hM : ∀ t ∈ Ioo a c, ¬ Unit1 K t) {P : Plane} (hP : Supp K a P) (ht : t₁ ∈ Ioo a c)
    (hP1 : Supp K t₁ P) : Single K a P ∨ (c < a + π ∧ Supp K c P) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h1' : ∃ A, Supp K a A ∧ A ≠ P := by
    unfold Single at h1; push Not at h1; exact h1
  obtain ⟨A, hA, hAP⟩ := h1'
  have ht1 := ht.1; have ht2 := ht.2
  set f := (a + t₁) / 2 with hf
  have hSf : Single K f P := fun y hy =>
    hP.unique H.comp hP1 (by linarith) (by linarith) (by linarith) hy
  have hPf : Supp K f P := hP.between H.comp hP1 (by linarith) (by linarith) (by linarith)
  obtain ⟨t₀, h3, h4, ⟨x, h5, h6⟩, h7⟩ := H.cut_seq f
  obtain rfl := hSf x h6
  rw [abs_lt] at h3
  rcases lt_trichotomy t₀ a with h | rfl | h
  · exact hAP (h5.unique H.comp h6 h (by linarith) (by linarith) hA)
  · obtain ⟨η, hη, e₀, he₀, h8⟩ := H.quant (f := f) (by linarith) (by linarith) hU
      (fun t ht => hM t ⟨ht.1, by linarith [ht.2]⟩) hP hPf hSf hA hAP
    obtain ⟨e, he, he', t, ht, h9⟩ := h7 η hη e₀ he₀
    linarith [h8 e he he' t ht]
  · have h8 : c ≤ t₀ := by
      by_contra hcon; push Not at hcon; exact hM t₀ ⟨h, hcon⟩ h4
    have h9 : Supp K c x := h6.between H.comp h5 (by linarith) h8 (by linarith)
    refine h2 (lt_of_le_of_ne hc ?_) h9
    rintro rfl
    exact H.not_both hP h9

end Red
end ReducedBody
