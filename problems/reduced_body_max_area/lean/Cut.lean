module

public import problems.reduced_body_max_area.lean.Basic

@[expose] public section

open Real Set Filter Topology
open scoped RealInnerProductSpace

namespace ReducedBody

/-- `x` is a point of `K` where the support function in the direction `u t` is attained. -/
def Supp (K : Set Plane) (t : ℝ) (x : Plane) : Prop := x ∈ K ∧ ⟪x, u t⟫ = h K t

/-- The width in the direction `u t` is `1`. -/
def Unit1 (K : Set Plane) (t : ℝ) : Prop := h K t + h K (t + π) = 1

/-- The part of `K` left after cutting a cap of height `e` in the direction `u f`. -/
def cut (K : Set Plane) (f e : ℝ) : Set Plane := K ∩ {x | ⟪x, u f⟫ ≤ h K f - e}

/-- Reduced bodies of thickness `1`, in terms of support functions. -/
structure Red (K : Set Plane) : Prop where
  comp : IsCompact K
  conv : Convex ℝ K
  ne : K.Nonempty
  one_le : ∀ t, 1 ≤ h K t + h K (t + π)
  red : ∀ L : Set Plane, IsCompact L → Convex ℝ L → L.Nonempty → L ⊆ K → L ≠ K →
    ∃ t, h L t + h L (t + π) < 1

theorem u_two_pi (t : ℝ) : u (t + 2 * π) = u t := by ext i; fin_cases i <;> simp [u]

theorem h_two_pi (K : Set Plane) (t : ℝ) : h K (t + 2 * π) = h K t := by rw [h, h, u_two_pi]

theorem h_pi_pi (K : Set Plane) (t : ℝ) : h K (t + π + π) = h K t := by
  rw [show t + π + π = t + 2 * π by ring, h_two_pi]

theorem Supp.two_pi {K : Set Plane} {t : ℝ} {x : Plane} (hx : Supp K t x) :
    Supp K (t + 2 * π) x := ⟨hx.1, by rw [u_two_pi, h_two_pi]; exact hx.2⟩

theorem Supp.of_two_pi {K : Set Plane} {t : ℝ} {x : Plane} (hx : Supp K (t + 2 * π) x) :
    Supp K t x := ⟨hx.1, by rw [← u_two_pi, ← h_two_pi]; exact hx.2⟩

theorem Unit1.pi {K : Set Plane} {t : ℝ} (ht : Unit1 K t) : Unit1 K (t + π) := by
  unfold Unit1 at *; rw [h_pi_pi]; linarith

theorem Unit1.sub_pi {K : Set Plane} {t : ℝ} (ht : Unit1 K t) : Unit1 K (t - π) := by
  have h1 := h_pi_pi K (t - π)
  unfold Unit1 at *
  rw [show t - π + π = t by ring] at *; linarith

theorem continuous_u : Continuous u := by
  unfold u; fun_prop

/-- A bound for the norms of the points of a compact set. -/
theorem exists_bound {K : Set Plane} (hK : IsCompact K) : ∃ R > 0, ∀ x ∈ K, ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  exact ⟨max R 1, by positivity, fun x hx => (hR x hx).trans (le_max_left _ _)⟩

theorem continuous_h {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) : Continuous (h K) := by
  obtain ⟨R, hR0, hR⟩ := exists_bound hK
  have key : ∀ s t, h K s - h K t ≤ R * ‖u s - u t‖ := by
    intro s t
    obtain ⟨x, hx, he⟩ := exists_h hK hne s
    have h1 := le_h hK hx t
    have h2 : ⟪x, u s - u t⟫ ≤ ‖x‖ * ‖u s - u t‖ := real_inner_le_norm _ _
    rw [inner_sub_right] at h2
    have h3 : ‖x‖ * ‖u s - u t‖ ≤ R * ‖u s - u t‖ := by gcongr; exact hR x hx
    linarith
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun s => R * ‖u s - u t‖) (𝓝 t) (𝓝 0) := by
    have : Continuous fun s => R * ‖u s - u t‖ := by have := continuous_u; fun_prop
    simpa using this.tendsto t
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) hlim
  rw [Real.norm_eq_abs, abs_le]
  have h1 := key s t; have h2 := key t s; rw [norm_sub_rev] at h2
  constructor <;> linarith

theorem u_comb (a b t : ℝ) : sin (b - a) • u t = sin (b - t) • u a + sin (t - a) • u b := by
  ext i; fin_cases i <;> simp [u, sin_sub] <;> nlinarith [sin_sq_add_cos_sq a, sin_sq_add_cos_sq b, sin_sq_add_cos_sq t]

theorem sin_pos' {x : ℝ} (h0 : 0 < x) (h1 : x < π) : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 h1

section
variable {K : Set Plane} (hK : IsCompact K)
include hK

theorem Supp.between {a b t : ℝ} {x : Plane} (ha : Supp K a x) (hb : Supp K b x)
    (h1 : a ≤ t) (h2 : t ≤ b) (h3 : b - a < π) : Supp K t x := by
  rcases h1.eq_or_lt with rfl | h1
  · exact ha
  refine ⟨ha.1, le_antisymm (le_h hK ha.1 t) ?_⟩
  obtain ⟨y, hy, he⟩ := exists_h hK ⟨x, ha.1⟩ t
  have hs : 0 < sin (b - a) := sin_pos' (by linarith) h3
  have hs1 : 0 ≤ sin (b - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs2 : 0 ≤ sin (t - a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have e : ∀ z : Plane, sin (b - a) * ⟪z, u t⟫ = sin (b - t) * ⟪z, u a⟫ + sin (t - a) * ⟪z, u b⟫ := by
    intro z
    rw [← real_inner_smul_right, u_comb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h4 := mul_le_mul_of_nonneg_left (le_h hK hy a) hs1
  have h5 := mul_le_mul_of_nonneg_left (le_h hK hy b) hs2
  have := e x; have := e y
  rw [ha.2, hb.2] at *
  rw [← he]; nlinarith

theorem Supp.unique {a b t : ℝ} {x y : Plane} (ha : Supp K a x) (hb : Supp K b x)
    (h1 : a < t) (h2 : t < b) (h3 : b - a < π) (hy : Supp K t y) : y = x := by
  have hs : 0 < sin (b - a) := sin_pos' (by linarith) h3
  have hs1 : 0 < sin (b - t) := sin_pos' (by linarith) (by linarith)
  have hs2 : 0 < sin (t - a) := sin_pos' (by linarith) (by linarith)
  have hx := ha.between hK hb h1.le h2.le h3
  have e : ∀ z : Plane, sin (b - a) * ⟪z, u t⟫ = sin (b - t) * ⟪z, u a⟫ + sin (t - a) * ⟪z, u b⟫ := by
    intro z
    rw [← real_inner_smul_right, u_comb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have ex := e x; have ey := e y
  rw [ha.2, hb.2, hx.2] at ex; rw [hy.2] at ey
  have l1 := le_h hK hy.1 a; have l2 := le_h hK hy.1 b
  have ea : ⟪y, u a⟫ = ⟪x, u a⟫ := by rw [ha.2]; nlinarith
  have eb : ⟪y, u b⟫ = ⟪x, u b⟫ := by rw [hb.2]; nlinarith
  rw [inner_u, inner_u] at ea eb
  rw [sin_sub] at hs
  have h0 : y 0 = x 0 := by
    have : (sin b * cos a - cos b * sin a) * (y 0 - x 0) = 0 := by linear_combination sin b * ea - sin a * eb
    rcases mul_eq_zero.mp this with h | h <;> linarith
  have h0' : y 1 = x 1 := by
    have : (sin b * cos a - cos b * sin a) * (y 1 - x 1) = 0 := by linear_combination cos a * eb - cos b * ea
    rcases mul_eq_zero.mp this with h | h <;> linarith
  ext i; fin_cases i <;> simp [h0, h0']

end

theorem isCompact_cut {K : Set Plane} (hK : IsCompact K) (f e : ℝ) : IsCompact (cut K f e) :=
  hK.inter_right (isClosed_le (by fun_prop) continuous_const)

theorem convex_cut {K : Set Plane} (hK : Convex ℝ K) (f e : ℝ) : Convex ℝ (cut K f e) := by
  refine hK.inter ?_
  have : {x : Plane | ⟪x, u f⟫ ≤ h K f - e} = {x | ⟪u f, x⟫ ≤ h K f - e} := by
    ext x; simp only [mem_ofPred_eq, real_inner_comm]
  rw [this]
  exact convex_halfSpace_le (innerSL ℝ (u f)).isLinear _

namespace Red
variable {K : Set Plane} (H : Red K)
include H

/-- The two support points in opposite directions are different. -/
theorem not_both {t : ℝ} {x : Plane} (h1 : Supp K t x) (h2 : Supp K (t + π) x) : False := by
  have := H.one_le t
  rw [← h1.2, ← h2.2, u_pi, inner_neg_right] at this; linarith

theorem cut_far (f : ℝ) : ∃ y ∈ K, ⟪y, u f⟫ ≤ h K f - 1 := by
  obtain ⟨y, hy, he⟩ := exists_h H.comp H.ne (f + π)
  refine ⟨y, hy, ?_⟩
  have := H.one_le f
  rw [← he, u_pi, inner_neg_right] at this; linarith

/-- Limit of the directions in which the cut bodies are too thin. -/
theorem cut_seq (f : ℝ) : ∃ t₀, |t₀ - f| < π ∧ Unit1 K t₀ ∧ (∃ x, Supp K t₀ x ∧ Supp K f x) ∧
    ∀ η > 0, ∀ e₀ > 0, ∃ e, 0 < e ∧ e < e₀ ∧ ∃ t, |t - t₀| < η ∧
      h (cut K f e) t + h (cut K f e) (t + π) < 1 := by
  obtain ⟨R, hR0, hR⟩ := exists_bound H.comp
  obtain ⟨y, hy, hyf⟩ := H.cut_far f
  have hcne : ∀ e ≤ 1, (cut K f e).Nonempty := fun e he => ⟨y, hy, by simp only [mem_ofPred_eq]; linarith⟩
  have hsub : ∀ e, cut K f e ⊆ K := fun e => inter_subset_left
  have hle : ∀ e ≤ 1, ∀ t, h (cut K f e) t ≤ h K t := by
    intro e he t
    obtain ⟨x, hx, hxe⟩ := exists_h (isCompact_cut H.comp f e) (hcne e he) t
    rw [← hxe]; exact le_h H.comp (hsub e hx) t
  have hge : ∀ e, 0 < e → e ≤ 1 → ∀ t, h K t - 2 * R * e ≤ h (cut K f e) t := by
    intro e he he1 t
    obtain ⟨x, hx, hxe⟩ := exists_h H.comp H.ne t
    have hz : (1 - e) • x + e • y ∈ cut K f e := by
      refine ⟨H.conv hx hy (by linarith) he.le (by ring), ?_⟩
      simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left]
      nlinarith [le_h H.comp hx f]
    have h1 := le_h (isCompact_cut H.comp f e) hz t
    simp only [inner_add_left, real_inner_smul_left] at h1
    have h2 : ∀ z ∈ K, |⟪z, u t⟫| ≤ R := fun z hz => by
      have := abs_real_inner_le_norm z (u t); rw [norm_u, mul_one] at this; exact this.trans (hR z hz)
    have h3 := abs_le.mp (h2 x hx); have h4 := abs_le.mp (h2 y hy)
    rw [← hxe]; nlinarith
  -- bad directions
  have hbad : ∀ n : ℕ, ∃ t ∈ Icc (f - π) (f + π),
      h (cut K f (1 / (n + 1))) t + h (cut K f (1 / (n + 1))) (t + π) < 1 ∧
      ∃ x, Supp K t x ∧ h K f - 1 / (n + 1) < ⟪x, u f⟫ := by
    intro n
    have he0 : (0 : ℝ) < 1 / (n + 1) := by positivity
    have he1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ n := by positivity
      linarith
    obtain ⟨x₁, hx₁, hx₁e⟩ := exists_h H.comp H.ne f
    obtain ⟨t, ht⟩ := H.red _ (isCompact_cut H.comp f _) (convex_cut H.conv f _) (hcne _ he1) (hsub _) (by
      intro hE
      have : x₁ ∈ cut K f (1 / (n + 1)) := by rw [hE]; exact hx₁
      have := this.2; simp only [mem_ofPred_eq] at this; linarith)
    -- one of the two sides is cut
    have hside : ∃ s, h (cut K f (1 / (n + 1))) s + h (cut K f (1 / (n + 1))) (s + π) < 1 ∧
        h (cut K f (1 / (n + 1))) s < h K s := by
      by_contra hcon
      push Not at hcon
      have h1 := hcon t ht
      have h2 := hcon (t + π) (by rw [h_pi_pi]; linarith)
      linarith [H.one_le t]
    obtain ⟨s, hs1, hs2⟩ := hside
    obtain ⟨s', ⟨hs', hs''⟩, k, hk⟩ : ∃ s' ∈ Ico (f - π) (f - π + 2 * π), ∃ k : ℤ, s' = s - k * (2 * π) := by
      refine ⟨toIcoMod two_pi_pos (f - π) s, toIcoMod_mem_Ico _ _ _, toIcoDiv two_pi_pos (f - π) s, ?_⟩
      rw [toIcoMod]; simp
    have hper : ∀ L : Set Plane, ∀ r, h L (r - k * (2 * π)) = h L r := by
      intro L r
      have : u (r - k * (2 * π)) = u r := by
        ext i; fin_cases i <;> simp [u, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
      rw [h, h, this]
    refine ⟨s', ⟨hs', by linarith⟩, ?_, ?_⟩
    · rw [hk, hper, show s - k * (2 * π) + π = (s + π) - k * (2 * π) by ring, hper]; exact hs1
    · obtain ⟨x, hx, hxe⟩ := exists_h H.comp H.ne s'
      refine ⟨x, ⟨hx, hxe⟩, ?_⟩
      by_contra hcon
      push Not at hcon
      have := le_h (isCompact_cut H.comp f (1 / (n + 1))) (x := x) ⟨hx, hcon⟩ s'
      rw [hxe, hk, hper, hper] at this; linarith
  choose t ht hthin x hx hxf using hbad
  obtain ⟨⟨t₀, x₀⟩, hmem, φ, hφ, hlim⟩ := (isCompact_Icc.prod H.comp).tendsto_subseq
    (x := fun n => (t n, x n)) (fun n => ⟨ht n, (hx n).1⟩)
  have hlt : Tendsto (fun n => t (φ n)) atTop (𝓝 t₀) := (continuous_fst.tendsto _).comp hlim
  have hlx : Tendsto (fun n => x (φ n)) atTop (𝓝 x₀) := (continuous_snd.tendsto _).comp hlim
  have hle0 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hc := continuous_h H.comp H.ne
  have hs0 : Supp K t₀ x₀ := by
    refine ⟨hmem.2, ?_⟩
    have h1 : Tendsto (fun n => ⟪x (φ n), u (t (φ n))⟫) atTop (𝓝 ⟪x₀, u t₀⟫) :=
      hlx.inner ((continuous_u.tendsto _).comp hlt)
    have h2 : Tendsto (fun n => h K (t (φ n))) atTop (𝓝 (h K t₀)) := (hc.tendsto _).comp hlt
    exact tendsto_nhds_unique (h1.congr fun n => (hx _).2) h2
  have hsf : Supp K f x₀ := by
    refine ⟨hmem.2, le_antisymm (le_h H.comp hmem.2 f) ?_⟩
    have h1 : Tendsto (fun n => ⟪x (φ n), u f⟫) atTop (𝓝 ⟪x₀, u f⟫) := hlx.inner tendsto_const_nhds
    have h2 : Tendsto (fun n => h K f - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (h K f - 0)) :=
      tendsto_const_nhds.sub hle0
    rw [sub_zero] at h2
    exact le_of_tendsto_of_tendsto' h2 h1 fun n => (hxf _).le
  have hun : Unit1 K t₀ := by
    refine le_antisymm ?_ (H.one_le t₀)
    have h1 : Tendsto (fun n => h K (t (φ n)) + h K (t (φ n) + π) - 4 * R * (1 / ((φ n : ℝ) + 1)))
        atTop (𝓝 (h K t₀ + h K (t₀ + π) - 4 * R * 0)) :=
      (((hc.tendsto _).comp hlt).add ((hc.tendsto _).comp (hlt.add_const π))).sub (hle0.const_mul _)
    rw [mul_zero, sub_zero] at h1
    refine le_of_tendsto' h1 fun n => ?_
    have he0 : (0 : ℝ) < 1 / ((φ n : ℝ) + 1) := by positivity
    have he1 : 1 / ((φ n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ φ n := by positivity
      linarith
    have h2 := hge _ he0 he1 (t (φ n)); have h3 := hge _ he0 he1 (t (φ n) + π)
    linarith [hthin (φ n)]
  have hne1 : t₀ ≠ f + π := by rintro rfl; exact H.not_both hsf hs0
  have hne2 : t₀ ≠ f - π := by
    rintro rfl; exact H.not_both hs0 (by rw [sub_add_cancel]; exact hsf)
  refine ⟨t₀, ?_, hun, ⟨x₀, hs0, hsf⟩, ?_⟩
  · rw [abs_lt]
    constructor
    · have := lt_of_le_of_ne hmem.1.1 hne2.symm; linarith
    · have := lt_of_le_of_ne hmem.1.2 hne1; linarith
  · intro η hη e₀ he₀
    have h1 : ∀ᶠ n in atTop, |t (φ n) - t₀| < η := by
      have := Metric.tendsto_nhds.mp hlt η hη; simpa [Real.dist_eq] using this
    have h2 : ∀ᶠ n in atTop, 1 / ((φ n : ℝ) + 1) < e₀ := hle0.eventually_lt_const he₀
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    exact ⟨_, by positivity, hn2, _, hn1, hthin _⟩

end Red
end ReducedBody
