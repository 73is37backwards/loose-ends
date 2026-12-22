module

public import problems.feldheim_tail_rate.lean.Basic

@[expose] public section

open MeasureTheory Set Filter

/-! # A real-analytic comparison lemma: windows with small second difference -/

namespace FeldheimRate

/-- The decay rate of the reciprocal slope: `(1/64) / φ(2u)²` from `a` on, and zero before. -/
noncomputable def kernel (φ : ℝ → ℝ) (a : ℝ) : ℝ → ℝ :=
  (Ici a).indicator fun u => (1 / 64) / φ (2 * u) ^ 2

/-- The reciprocal of the slope of the comparison function. -/
noncomputable def recipSlope (φ : ℝ → ℝ) (a lam y : ℝ) : ℝ :=
  1 / lam - ∫ u in a..y, kernel φ a u

/-- The convex comparison function. -/
noncomputable def compare (φ : ℝ → ℝ) (a lam y : ℝ) : ℝ :=
  ∫ u in a..y, 1 / recipSlope φ a lam u

variable {φ : ℝ → ℝ} {a lam : ℝ}

lemma kernel_nonneg (u : ℝ) : 0 ≤ kernel φ a u :=
  indicator_nonneg (fun _ _ => div_nonneg (by norm_num) (sq_nonneg _)) u

lemma kernel_intervalIntegrable (hφ : Monotone φ) (hφ1 : ∀ z, 1 ≤ φ z) (x y : ℝ) :
    IntervalIntegrable (kernel φ a) volume x y := by
  have h : Antitone fun u => (1 / 64 : ℝ) / φ (2 * u) ^ 2 := fun u v huv => by
    have h0 : 0 < φ (2 * u) := zero_lt_one.trans_le (hφ1 _)
    have h1 : φ (2 * u) ≤ φ (2 * v) := hφ (by linarith)
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos h0 2)
      (pow_le_pow_left₀ h0.le h1 2)
  have hi := h.intervalIntegrable (μ := volume) (a := x) (b := y)
  exact ⟨hi.1.indicator measurableSet_Ici, hi.2.indicator measurableSet_Ici⟩

lemma recipSlope_sub (hφ : Monotone φ) (hφ1 : ∀ z, 1 ≤ φ z) (x y : ℝ) :
    recipSlope φ a lam x - recipSlope φ a lam y = ∫ u in x..y, kernel φ a u := by
  have := intervalIntegral.integral_add_adjacent_intervals
    (kernel_intervalIntegrable (a := a) hφ hφ1 a x) (kernel_intervalIntegrable hφ hφ1 x y)
  unfold recipSlope
  linarith

lemma recipSlope_antitone (hφ : Monotone φ) (hφ1 : ∀ z, 1 ≤ φ z) :
    Antitone (recipSlope φ a lam) := fun x y hxy => by
  have h := recipSlope_sub (a := a) (lam := lam) hφ hφ1 x y
  have : 0 ≤ ∫ u in x..y, kernel φ a u :=
    intervalIntegral.integral_nonneg hxy fun u _ => kernel_nonneg u
  linarith

lemma recipSlope_continuous (hφ : Monotone φ) (hφ1 : ∀ z, 1 ≤ φ z) :
    Continuous (recipSlope φ a lam) :=
  continuous_const.sub
    (intervalIntegral.continuous_primitive (kernel_intervalIntegrable hφ hφ1) a)

lemma recipSlope_of_le {y : ℝ} (hy : y ≤ a) : recipSlope φ a lam y = 1 / lam := by
  have : ∫ u in a..y, kernel φ a u = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards [Measure.ae_ne volume a] with u hu hmem
    rw [uIoc_of_ge hy] at hmem
    exact indicator_of_notMem (fun h : a ≤ u => hu (le_antisymm hmem.2 h)) _
  rw [recipSlope, this, sub_zero]

/-- The reciprocal slope is positive exactly up to some finite point `b > a`. -/
lemma exists_blowup (hφ : Monotone φ) (hφ1 : ∀ z, 1 ≤ φ z) (hlam : 0 < lam)
    (hdiv : ∃ b', a < b' ∧ 64 / lam < ∫ u in a..b', 1 / φ (2*u)^2) :
    ∃ b, a < b ∧ recipSlope φ a lam b ≤ 0 ∧ ∀ y < b, 0 < recipSlope φ a lam y := by
  obtain ⟨b', hab', hI⟩ := hdiv
  have hb' : recipSlope φ a lam b' ≤ 0 := by
    have h : ∫ u in a..b', kernel φ a u = (1 / 64) * ∫ u in a..b', 1 / φ (2*u)^2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hab'.le] at hu
      rw [kernel, indicator_of_mem (show u ∈ Ici a from hu.1)]
      ring
    have h64 : (1 / 64 : ℝ) * (64 / lam) = 1 / lam := by ring
    rw [recipSlope, h]
    linarith [mul_lt_mul_of_pos_left hI (show (0:ℝ) < 1 / 64 by norm_num)]
  have hpos : ∀ y ≤ a, 0 < recipSlope φ a lam y := fun y hy => by
    rw [recipSlope_of_le hy]
    exact one_div_pos.2 hlam
  set S := {y | recipSlope φ a lam y ≤ 0} with hS
  have hne : S.Nonempty := ⟨b', hb'⟩
  have hbdd : BddBelow S := ⟨a, fun y hy => by
    by_contra h
    exact not_lt.2 hy (hpos y (not_le.1 h).le)⟩
  have hmem : sInf S ∈ S :=
    (isClosed_le (recipSlope_continuous hφ hφ1) continuous_const).csInf_mem hne hbdd
  refine ⟨sInf S, ?_, hmem, fun y hy => ?_⟩
  · by_contra h
    exact not_lt.2 hmem (hpos _ (not_lt.1 h))
  · by_contra h
    exact not_le.2 hy (csInf_le hbdd (not_lt.1 h))

section Slope

variable {b : ℝ}

lemma slope_intervalIntegrable (hφ : Monotone φ) (hφ1 : ∀ z, 1 ≤ φ z)
    (hpos : ∀ y < b, 0 < recipSlope φ a lam y) {x y : ℝ} (hx : x < b) (hy : y < b) :
    IntervalIntegrable (fun u => 1 / recipSlope φ a lam u) volume x y := by
  refine MonotoneOn.intervalIntegrable fun u _ v hv huv => ?_
  have hvb : v < b := lt_of_le_of_lt hv.2 (max_lt hx hy)
  exact one_div_le_one_div_of_le (hpos v hvb) (recipSlope_antitone hφ hφ1 huv)

lemma compare_sub (hφ : Monotone φ) (hφ1 : ∀ z, 1 ≤ φ z)
    (hpos : ∀ y < b, 0 < recipSlope φ a lam y) (hab : a < b) {x y : ℝ} (hx : x < b)
    (hy : y < b) :
    compare φ a lam y - compare φ a lam x = ∫ u in x..y, 1 / recipSlope φ a lam u := by
  have := intervalIntegral.integral_add_adjacent_intervals
    (slope_intervalIntegrable hφ hφ1 hpos hab hx) (slope_intervalIntegrable hφ hφ1 hpos hx hy)
  unfold compare
  linarith

lemma compare_of_le {y : ℝ} (hy : y ≤ a) : compare φ a lam y = lam * (y - a) := by
  have : EqOn (fun u => 1 / recipSlope φ a lam u) (fun _ => lam) (uIcc a y) := fun u hu => by
    rw [uIcc_of_ge hy] at hu
    simp only [recipSlope_of_le hu.2, one_div_one_div]
  rw [compare, intervalIntegral.integral_congr this, intervalIntegral.integral_const,
    smul_eq_mul, mul_comm]

lemma neg_le_compare (hlam : 0 < lam) (ha : 0 ≤ a)
    (hpos : ∀ y < b, 0 < recipSlope φ a lam y) {y : ℝ} (hy0 : 0 ≤ y) (hy : y < b) :
    -(lam * a) ≤ compare φ a lam y := by
  rcases le_total y a with h | h
  · rw [compare_of_le h]
    nlinarith [mul_nonneg hlam.le hy0]
  · have : 0 ≤ compare φ a lam y :=
      intervalIntegral.integral_nonneg h fun u hu =>
        (one_div_pos.2 (hpos u (hu.2.trans_lt hy))).le
    nlinarith [mul_nonneg hlam.le ha]

/-- A point where `H - compare` is within `1/8` of its supremum lies to the right of `a₁`. -/
lemma exists_near_max {H : ℝ → ℝ} {a₁ : ℝ} (hH : Monotone H) (hlam : 0 < lam) (ha₁ : 0 < a₁) (haa : a₁ < a) (hab : a < b)
    (hstart : H a₁ + 1 < lam * a) (hHa : 2 * lam * a ≤ H a)
    (hpos : ∀ y < b, 0 < recipSlope φ a lam y) :
    ∃ z, a₁ ≤ z ∧ z < b ∧ ∀ y, 0 ≤ y → y < b →
      H y - H z ≤ compare φ a lam y - compare φ a lam z + 1 / 8 := by
  have ha : 0 < a := ha₁.trans haa
  set S := (fun y => H y - compare φ a lam y) '' Ico 0 b with hS
  have hbdd : BddAbove S := by
    refine ⟨H b + lam * a, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have := neg_le_compare hlam ha.le hpos hy.1 hy.2
    have := hH hy.2.le
    dsimp only
    linarith
  have hle : ∀ y, 0 ≤ y → y < b → H y - compare φ a lam y ≤ sSup S := fun y h0 h1 =>
    le_csSup hbdd ⟨y, ⟨h0, h1⟩, rfl⟩
  have hne : S.Nonempty := ⟨_, 0, ⟨le_rfl, ha.trans hab⟩, rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ :=
    exists_lt_of_lt_csSup hne (show sSup S - 1 / 8 < sSup S by linarith)
  dsimp only at hlt
  refine ⟨z, ?_, hz.2, fun y h0 h1 => by linarith [hle y h0 h1]⟩
  by_contra h
  have hza : z ≤ a := (not_le.1 h).le.trans haa.le
  have h1 := hH (not_le.1 h).le
  have h2 := hle a ha.le hab
  rw [compare_of_le le_rfl, sub_self, mul_zero] at h2
  rw [compare_of_le hza] at hlt
  nlinarith [mul_nonneg hlam.le hz.1]

end Slope

/-- Past `z / 2`, the reciprocal slope decays at rate at most `(1/64) / (φ z)²`. -/
lemma recipSlope_sub_le (hφ : Monotone φ) (hφ1 : ∀ z, 1 ≤ φ z) {z x y : ℝ}
    (hx : z / 2 ≤ x) (hxy : x ≤ y) :
    recipSlope φ a lam x - recipSlope φ a lam y ≤ (1 / 64) / φ z ^ 2 * (y - x) := by
  rw [recipSlope_sub hφ hφ1]
  have h0 : 0 < φ z := zero_lt_one.trans_le (hφ1 _)
  have h : ∀ u ∈ Icc x y, kernel φ a u ≤ (1 / 64) / φ z ^ 2 := fun u hu => by
    rw [kernel, indicator_apply]
    split_ifs
    swap
    · exact div_nonneg (by norm_num) (sq_nonneg _)
    have h1 : φ z ≤ φ (2 * u) := hφ (by linarith [hu.1])
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos h0 2) (pow_le_pow_left₀ h0.le h1 2)
  have := intervalIntegral.integral_mono_on hxy (kernel_intervalIntegrable hφ hφ1 x y)
    intervalIntegrable_const h
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (y - x)] at this

/-- On the window of radius `4 φ(z) g(z)`, the comparison function is nearly linear. -/
lemma compare_window {b z s : ℝ} (hφ : Monotone φ) (hφ1 : ∀ z, 1 ≤ φ z)
    (hpos : ∀ y < b, 0 < recipSlope φ a lam y) (hbb : recipSlope φ a lam b ≤ 0)
    (hab : a < b) (hz : z < b) (hs : s = 4 * φ z * recipSlope φ a lam z) (hsz : s ≤ z / 2) :
    z + s < b ∧
    (∀ t, 0 ≤ t → t ≤ s →
      compare φ a lam (z + t) + compare φ a lam (z - t) - 2 * compare φ a lam z ≤ 4 / 15) ∧
    64 * φ z / 17 ≤ compare φ a lam z - compare φ a lam (z - s) := by
  set g := recipSlope φ a lam with hg
  have hanti : Antitone g := recipSlope_antitone hφ hφ1
  have hgz : 0 < g z := hpos z hz
  have hp : 0 < φ z := zero_lt_one.trans_le (hφ1 _)
  have hs0 : 0 < s := hs ▸ by positivity
  have hcs : (1 / 64) / φ z ^ 2 * s ≤ g z / 16 := by
    have : (1 / 64) / φ z ^ 2 * s = g z / 16 / φ z := by
      rw [hs]
      field_simp
      ring
    rw [this]
    exact div_le_self (by positivity) (hφ1 z)
  have hc : 0 ≤ (1 / 64) / φ z ^ 2 := by positivity
  have hleft : ∀ τ, 0 ≤ τ → τ ≤ s → g (z - τ) - g z ≤ (1 / 64) / φ z ^ 2 * τ :=
    fun τ h0 h1 => by
      have := recipSlope_sub_le (a := a) (lam := lam) hφ hφ1 (z := z) (x := z - τ) (y := z)
        (by linarith) (by linarith)
      rwa [sub_sub_cancel] at this
  have hright : ∀ τ, 0 ≤ τ → g z - g (z + τ) ≤ (1 / 64) / φ z ^ 2 * τ :=
    fun τ h0 => by
      have := recipSlope_sub_le (a := a) (lam := lam) hφ hφ1 (z := z) (x := z) (y := z + τ)
        (by linarith) (by linarith)
      rwa [add_sub_cancel_left] at this
  have hgp : ∀ τ, 0 ≤ τ → τ ≤ s → 15 / 16 * g z ≤ g (z + τ) := fun τ h0 h1 => by
    linarith [hright τ h0, mul_le_mul_of_nonneg_left h1 hc]
  have hzs : z + s < b := by
    by_contra h
    have : g (z + s) ≤ 0 := (hanti (not_lt.1 h)).trans hbb
    linarith [hgp s hs0.le le_rfl]
  refine ⟨hzs, fun t ht0 hts => ?_, ?_⟩
  · have hzt : z + t < b := by linarith
    have hzt' : z - t < b := by linarith
    have hi1 : IntervalIntegrable (fun τ => 1 / g (z + τ)) volume 0 t := by
      have := (slope_intervalIntegrable hφ hφ1 hpos hz hzt).comp_add_left z
      rwa [sub_self, add_sub_cancel_left] at this
    have hi2 : IntervalIntegrable (fun τ => 1 / g (z - τ)) volume 0 t := by
      have := (slope_intervalIntegrable hφ hφ1 hpos hz hzt').comp_sub_left z
      rwa [sub_self, sub_sub_cancel] at this
    have heq : compare φ a lam (z + t) + compare φ a lam (z - t) - 2 * compare φ a lam z
        = ∫ τ in (0:ℝ)..t, (1 / g (z + τ) - 1 / g (z - τ)) := by
      rw [intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_comp_add_left (fun u => 1 / g u),
        intervalIntegral.integral_comp_sub_left (fun u => 1 / g u), add_zero, sub_zero,
        ← compare_sub hφ hφ1 hpos hab hz hzt, ← compare_sub hφ hφ1 hpos hab hzt' hz]
      ring
    set K := 32 / 15 * ((1 / 64) / φ z ^ 2) / g z ^ 2 with hK
    have hpt : ∀ τ ∈ Icc 0 t, 1 / g (z + τ) - 1 / g (z - τ) ≤ K * τ := fun τ hτ => by
      have h1 : τ ≤ s := hτ.2.trans hts
      have hP := hgp τ hτ.1 h1
      have hM : g z ≤ g (z - τ) := hanti (by linarith [hτ.1])
      have hP0 : 0 < g (z + τ) := by linarith
      have hM0 : 0 < g (z - τ) := by linarith
      rw [div_sub_div _ _ hP0.ne' hM0.ne', one_mul, mul_one]
      have hnum : g (z - τ) - g (z + τ) ≤ 2 * ((1 / 64) / φ z ^ 2) * τ := by
        linarith [hleft τ hτ.1 h1, hright τ hτ.1]
      have hden : 15 / 16 * g z * g z ≤ g (z + τ) * g (z - τ) :=
        mul_le_mul hP hM hgz.le hP0.le
      refine (div_le_div₀ (mul_nonneg (mul_nonneg zero_le_two hc) hτ.1) hnum
        (by positivity) hden).trans_eq ?_
      rw [hK]
      field_simp
      ring
    have hmono := intervalIntegral.integral_mono_on ht0 (hi1.sub hi2)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 t) hpt
    have hval : ∫ τ in (0:ℝ)..t, K * τ = K * (t ^ 2 / 2) := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    have hK0 : 0 ≤ K := by positivity
    have hfin : K * (s ^ 2 / 2) = 4 / 15 := by
      rw [hK, hs]
      field_simp
      ring
    rw [heq, ← hfin]
    exact hmono.trans (hval.le.trans (by gcongr))
  · have hzs' : z - s < b := by linarith
    rw [compare_sub hφ hφ1 hpos hab hzs' hz]
    have hm : g (z - s) ≤ 17 / 16 * g z := by
      linarith [hleft s hs0.le le_rfl]
    have hpt : ∀ u ∈ Icc (z - s) z, 1 / (17 / 16 * g z) ≤ 1 / g u := fun u hu =>
      one_div_le_one_div_of_le (hpos u (hu.2.trans_lt hz)) ((hanti hu.1).trans hm)
    have hmono := intervalIntegral.integral_mono_on (by linarith : z - s ≤ z)
      intervalIntegrable_const (slope_intervalIntegrable hφ hφ1 hpos hzs' hz) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hmono
    refine le_trans (le_of_eq ?_) hmono
    rw [hs]
    field_simp
    ring

/-- A monotone `H` that overtakes the slope `lam` has a window `[z - s, z + s]` on which its
second difference is at most `1`, while it rises by at least `3 φ z` on the left half. -/
theorem exists_window {H φ : ℝ → ℝ} {a₁ a lam : ℝ} (hH : Monotone H) (hφ : Monotone φ)
    (hφ1 : ∀ z, 1 ≤ φ z) (hlam : 0 < lam) (ha₁ : 0 < a₁) (haa : a₁ < a)
    (hlin : ∀ z, a₁ ≤ z → φ z ≤ lam * z / 8)
    (hstart : H a₁ + 1 < lam * a) (hHa : 2 * lam * a ≤ H a)
    (hdiv : ∃ b', a < b' ∧ 64 / lam < ∫ u in a..b', 1 / φ (2*u)^2) :
    ∃ z s, a₁ ≤ z ∧ 0 < s ∧ s ≤ z / 2 ∧
      (∀ t, 0 < t → t ≤ s → H (z+t) + H (z-t) - 2 * H z ≤ 1) ∧
      3 * φ z ≤ H z - H (z - s) := by
  obtain ⟨b, hab, hbb, hpos⟩ := exists_blowup hφ hφ1 hlam hdiv
  obtain ⟨z, hz1, hzb, hmax⟩ :=
    exists_near_max hH hlam ha₁ haa hab hstart hHa hpos
  have hgz := hpos z hzb
  have hp : 0 < φ z := zero_lt_one.trans_le (hφ1 _)
  set s := 4 * φ z * recipSlope φ a lam z with hs
  have hs0 : 0 < s := by positivity
  have hsz : s ≤ z / 2 := by
    have hg : recipSlope φ a lam z ≤ 1 / lam := by
      have h := recipSlope_antitone (a := a) (lam := lam) hφ hφ1
        (show min a z ≤ z from min_le_right _ _)
      rwa [recipSlope_of_le (min_le_left _ _)] at h
    calc s ≤ 4 * (lam * z / 8) * (1 / lam) := by
          have := hlin z hz1
          exact mul_le_mul (by linarith) hg hgz.le (by linarith)
      _ = z / 2 := by
          field_simp
          ring
  obtain ⟨hzs, hsecond, hrise⟩ := compare_window hφ hφ1 hpos hbb hab hzb hs hsz
  refine ⟨z, s, hz1, hs0, hsz, fun t ht0 hts => ?_, ?_⟩
  · have h1 := hmax (z + t) (by linarith) (by linarith)
    have h2 := hmax (z - t) (by linarith) (by linarith)
    have h3 := hsecond t ht0.le hts
    linarith
  · have h1 := hmax (z - s) (by linarith) (by linarith)
    have := hφ1 z
    linarith

end FeldheimRate
