module

public import problems.homogeneous_finite_sections.lean.Basic
public import problems.homogeneous_finite_sections.lean.Schur

/-!
# Lower bound for the norm of convolution operators on a long interval

Testing the bilinear form on powers of a half sine wave shows that
`convNorm p k L ≥ mass k - (2π² spread k / (p q) + o(1)) / L²`.
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped ENNReal Topology

namespace HomogeneousSections

/-- The defect in Young's inequality for `s ^ (2 / q) * t ^ (2 / p)`. -/
private noncomputable def gap (p q s t : ℝ) : ℝ :=
  s ^ 2 / q + t ^ 2 / p - s ^ (2 / q) * t ^ (2 / p)

private lemma gap_swap (p q s t : ℝ) : gap p q s t = gap q p t s := by
  unfold gap; ring

private lemma gap_nonneg {p q s t : ℝ} (hpq : p.HolderConjugate q) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ gap p q s t := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have h := Real.young_inequality_of_nonneg (rpow_nonneg hs (2 / q))
    (rpow_nonneg ht (2 / p)) hpq.symm
  rw [← rpow_mul hs, ← rpow_mul ht, div_mul_cancel₀ _ hq.ne', div_mul_cancel₀ _ hp.ne',
    rpow_two, rpow_two] at h
  unfold gap; linarith

/-- The second order behaviour of `gap p q 1` at `1`. -/
private lemma gap_one_near {p q δ : ℝ} (hpq : p.HolderConjugate q) (hδ : 0 < δ) :
    ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ ∀ x, |x - 1| ≤ ρ → gap p q 1 x ≤ (2 / (p * q) + δ) * (x - 1) ^ 2 := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  set a := 2 / p with ha
  set K := 2 / (p * q) + δ with hK
  have hab : a + 2 / q = 2 := by
    have h := hpq.inv_add_inv_eq_one
    rw [ha, div_eq_mul_inv, div_eq_mul_inv, ← mul_add, h, mul_one]
  have hK2 : a * (2 - a) - 2 * K = -(2 * δ) := by
    rw [show 2 - a = 2 / q by linarith, ha, hK]; field_simp; ring
  set g1 : ℝ → ℝ := fun x => a * (x - x ^ (a - 1)) - 2 * K * (x - 1) with hg1
  set g2 : ℝ → ℝ := fun x => a * (1 - (a - 1) * x ^ (a - 1 - 1)) - 2 * K with hg2
  have hd1 : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun x => 1 / q + x ^ 2 / p - x ^ a - K * (x - 1) ^ 2) (g1 x) x := by
    intro x hx
    have h := ((((hasDerivAt_pow 2 x).div_const p).const_add (1 / q)).sub
      (hasDerivAt_rpow_const (p := a) (Or.inl hx.ne'))).sub
      ((((hasDerivAt_id x).sub_const 1).pow 2).const_mul K)
    refine h.congr_deriv ?_
    simp only [hg1, ha, id_eq]; push_cast; ring
  have hd2 : ∀ x : ℝ, 0 < x → HasDerivAt g1 (g2 x) x := by
    intro x hx
    have h := (((hasDerivAt_id x).sub (hasDerivAt_rpow_const (p := a - 1)
      (Or.inl hx.ne'))).const_mul a).sub (((hasDerivAt_id x).sub_const 1).const_mul (2 * K))
    refine h.congr_deriv ?_
    simp only [hg2, mul_one]
  have hcont : ContinuousAt g2 1 := by
    have : ContinuousAt (fun x : ℝ => x ^ (a - 1 - 1)) 1 :=
      continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
    exact ((continuousAt_const.sub (continuousAt_const.mul this)).const_mul a).sub
      continuousAt_const
  have hneg : g2 1 < 0 := by
    have : g2 1 = a * (2 - a) - 2 * K := by simp only [hg2, one_rpow]; ring
    rw [this, hK2]; linarith
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_lt_const hneg)
  set ρ := min (r / 2) (1 / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρr : ρ < r := (min_le_left _ _).trans_lt (by linarith)
  have hρ1 : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨ρ, hρ0, hρ1, fun x hx => ?_⟩
  have hpos : ∀ y ∈ Icc (1 - ρ) (1 + ρ), 0 < y := fun y hy => by linarith [hy.1]
  have hanti : AntitoneOn g1 (Icc (1 - ρ) (1 + ρ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g2) (convex_Icc _ _)
      (fun y hy => (hd2 y (hpos y hy)).continuousAt.continuousWithinAt)
      (fun y hy => (hd2 y (hpos y (interior_subset hy))).hasDerivWithinAt) fun y hy => ?_
    have hy' := interior_subset hy
    refine (hball ?_).le
    rw [Real.dist_eq]
    exact (abs_le.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩).trans_lt hρr
  have h10 : g1 1 = 0 := by simp [hg1]
  have h1mem : (1 : ℝ) ∈ Icc (1 - ρ) (1 + ρ) := ⟨by linarith, by linarith⟩
  have hx' := abs_le.1 hx
  have hxmem : x ∈ Icc (1 - ρ) (1 + ρ) := ⟨by linarith, by linarith⟩
  set g : ℝ → ℝ := fun x => 1 / q + x ^ 2 / p - x ^ a - K * (x - 1) ^ 2 with hg
  have hg10 : g 1 = 0 := by
    have h := hpq.inv_add_inv_eq_one
    simp only [hg, one_pow, one_rpow, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero, one_div]
    linarith
  have hgle : g x ≤ g 1 := by
    rcases le_total x 1 with h | h
    · have hmono : MonotoneOn g (Icc (1 - ρ) 1) := by
        have hs : Icc (1 - ρ) 1 ⊆ Icc (1 - ρ) (1 + ρ) := Icc_subset_Icc_right (by linarith)
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g1) (convex_Icc _ _)
          (fun y hy => (hd1 y (hpos y (hs hy))).continuousAt.continuousWithinAt)
          (fun y hy => (hd1 y (hpos y (hs (interior_subset hy)))).hasDerivWithinAt) fun y hy => ?_
        have hy' := interior_subset hy
        rw [← h10]; exact hanti (hs hy') h1mem hy'.2
      exact hmono ⟨hxmem.1, h⟩ ⟨by linarith, le_rfl⟩ h
    · have hanti' : AntitoneOn g (Icc 1 (1 + ρ)) := by
        have hs : Icc 1 (1 + ρ) ⊆ Icc (1 - ρ) (1 + ρ) := Icc_subset_Icc_left (by linarith)
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g1) (convex_Icc _ _)
          (fun y hy => (hd1 y (hpos y (hs hy))).continuousAt.continuousWithinAt)
          (fun y hy => (hd1 y (hpos y (hs (interior_subset hy)))).hasDerivWithinAt) fun y hy => ?_
        have hy' := interior_subset hy
        rw [← h10]; exact hanti h1mem (hs hy') hy'.1
      exact hanti' ⟨le_rfl, by linarith⟩ ⟨h, hxmem.2⟩ h
  rw [hg10] at hgle
  have : gap p q 1 x = g x + K * (x - 1) ^ 2 := by simp only [gap, hg, ← ha, one_rpow]; ring
  linarith

private lemma gap_homog {p q s x : ℝ} (hpq : p.HolderConjugate q) (hs : 0 ≤ s) (hx : 0 ≤ x) :
    gap p q s (s * x) = s ^ 2 * gap p q 1 x := by
  have h2 : s ^ (2 / q) * s ^ (2 / p) = s ^ 2 := by
    have h : 2 / q + 2 / p = 2 := by
      have := hpq.inv_add_inv_eq_one
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, add_comm, this, mul_one]
    rw [← rpow_add_of_nonneg hs (div_nonneg zero_le_two hpq.symm.nonneg)
      (div_nonneg zero_le_two hpq.nonneg), h, rpow_two]
  simp only [gap, mul_rpow hs hx, one_rpow]
  linear_combination (-(x ^ (2 / p))) * h2

/-- Near diagonal and global quadratic bounds for `gap`, when `t ≤ s`. -/
private lemma gap_le_of_le {p q δ : ℝ} (hpq : p.HolderConjugate q) (hδ : 0 < δ) :
    ∃ ρ C, 0 < ρ ∧ 0 ≤ C ∧ ∀ s t, 0 ≤ t → t ≤ s →
      gap p q s t ≤ C * (s - t) ^ 2 ∧
        (s - t ≤ ρ * s → gap p q s t ≤ (2 / (p * q) + δ) * (s - t) ^ 2) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  obtain ⟨ρ, hρ, hρ1, h⟩ := gap_one_near hpq hδ
  set K := 2 / (p * q) + δ
  refine ⟨ρ, max K (1 / ρ ^ 2), hρ, le_max_of_le_right (by positivity), fun s t ht hts => ?_⟩
  rcases (ht.trans hts).eq_or_lt with hs | hs
  · obtain rfl : t = 0 := by linarith
    subst hs
    have : gap p q 0 0 = 0 := by
      simp [gap, zero_rpow (div_ne_zero two_ne_zero hq.ne')]
    simp [this]
  set x := t / s with hx
  have hx0 : 0 ≤ x := div_nonneg ht hs.le
  have hx1 : x ≤ 1 := (div_le_one hs).2 hts
  have htx : t = s * x := by rw [hx]; field_simp
  have hsq : (s - t) ^ 2 = s ^ 2 * (x - 1) ^ 2 := by rw [htx]; ring
  have hgap : gap p q s t = s ^ 2 * gap p q 1 x := by rw [htx, gap_homog hpq hs.le hx0]
  have near : 1 - x ≤ ρ → gap p q s t ≤ K * (s - t) ^ 2 := by
    intro hxρ
    rw [hgap, hsq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h x (abs_le.2 ⟨by linarith, by linarith⟩)) (sq_nonneg s)
  refine ⟨?_, fun hst => near ?_⟩
  · by_cases hxρ : 1 - x ≤ ρ
    · exact (near hxρ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have h1 : gap p q 1 x ≤ 1 := by
      have hpqi := hpq.inv_add_inv_eq_one
      have h2 : x ^ 2 / p ≤ p⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.2 hp.le) (pow_le_one₀ hx0 hx1)
      have h3 : 0 ≤ x ^ (2 / p) := rpow_nonneg hx0 _
      simp only [gap, one_rpow, one_pow, one_mul, one_div]
      linarith
    have h2 : 1 ≤ 1 / ρ ^ 2 * (x - 1) ^ 2 := by
      rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
      nlinarith [not_le.1 hxρ]
    calc gap p q s t ≤ s ^ 2 * (1 / ρ ^ 2 * (x - 1) ^ 2) := by
          rw [hgap]; exact mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg s)
      _ = 1 / ρ ^ 2 * (s - t) ^ 2 := by rw [hsq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · rw [htx] at hst
    exact le_of_mul_le_mul_right (by linarith) hs

private lemma gap_le {p q δ : ℝ} (hpq : p.HolderConjugate q) (hδ : 0 < δ) :
    ∃ ρ C, 0 < ρ ∧ 0 ≤ C ∧ ∀ s t, 0 ≤ s → 0 ≤ t →
      gap p q s t ≤ C * (s - t) ^ 2 ∧
        (|s - t| ≤ ρ * max s t → gap p q s t ≤ (2 / (p * q) + δ) * (s - t) ^ 2) := by
  obtain ⟨ρ1, C1, hρ1, hC1, h1⟩ := gap_le_of_le hpq hδ
  obtain ⟨ρ2, C2, hρ2, _, h2⟩ := gap_le_of_le hpq.symm hδ
  refine ⟨min ρ1 ρ2, max C1 C2, lt_min hρ1 hρ2, le_max_of_le_left hC1, fun s t hs ht => ?_⟩
  rcases le_total t s with h | h
  · obtain ⟨hC, hn⟩ := h1 s t ht h
    refine ⟨hC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)), fun hr => ?_⟩
    rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_left h] at hr
    exact hn (hr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hs))
  · obtain ⟨hC, hn⟩ := h2 t s hs h
    rw [← gap_swap, sub_sq_comm] at hC hn
    rw [mul_comm q] at hn
    refine ⟨hC.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)), fun hr => ?_⟩
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), max_eq_right h] at hr
    exact hn (hr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht))

/-- The half sine wave on `(0, l)`, extended by zero. -/
private noncomputable def wave (l s : ℝ) : ℝ := sin (π * min (max s 0) l / l)

private lemma continuous_wave (l : ℝ) : Continuous (wave l) := by
  unfold wave; fun_prop

private lemma wave_of_mem {l s : ℝ} (hs : s ∈ Icc 0 l) : wave l s = sin (π / l * s) := by
  rw [wave, max_eq_left hs.1, min_eq_left hs.2, mul_div_right_comm]

private lemma wave_of_notMem {l s : ℝ} (hl : 0 < l) (hs : s ∉ Ioo 0 l) : wave l s = 0 := by
  rcases le_or_gt s 0 with h | h
  · simp [wave, max_eq_right h, hl.le]
  have h' : l ≤ s := not_lt.1 fun h' => hs ⟨h, h'⟩
  simp [wave, max_eq_left h.le, min_eq_right h', hl.ne']

private lemma wave_nonneg {l : ℝ} (hl : 0 < l) (s : ℝ) : 0 ≤ wave l s := by
  have h0 : 0 ≤ min (max s 0) l := le_min (le_max_right _ _) hl.le
  refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  rw [div_le_iff₀ hl]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) pi_pos.le

private lemma wave_sub_le {l : ℝ} (hl : 0 < l) (s t : ℝ) :
    |wave l s - wave l t| ≤ π / l * |s - t| := by
  have h := lipschitzWith_sin.dist_le_mul (π * min (max s 0) l / l) (π * min (max t 0) l / l)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
  refine h.trans ?_
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hl,
    mul_div_right_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (abs_max_sub_max_le_abs _ _ _) (by simp))

/-- The wave is small only near the ends of its support. -/
private lemma wave_small {l r s : ℝ} (hl : 0 < l) (hs : s ∈ Ioo 0 l) (h : wave l s < 2 * r / l) :
    s ∈ Ioo 0 r ∪ Ioo (l - r) l := by
  have key : ∀ u, 0 ≤ u → u ≤ l / 2 → 2 * u / l ≤ sin (π / l * u) := by
    intro u hu hul
    have h1 : π / l * u ≤ π / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hl two_pos]
      nlinarith [pi_pos]
    have := mul_le_sin (by positivity : 0 ≤ π / l * u) h1
    calc 2 * u / l = 2 / π * (π / l * u) := by field_simp
      _ ≤ _ := this
  rw [wave_of_mem (Ioo_subset_Icc_self hs)] at h
  rcases le_total s (l / 2) with h2 | h2
  · have := (key s hs.1.le h2).trans_lt h
    exact Or.inl ⟨hs.1, by rw [div_lt_div_iff_of_pos_right hl] at this; linarith⟩
  · have := key (l - s) (by linarith [hs.2]) (by linarith)
    rw [show π / l * (l - s) = π - π / l * s by field_simp, sin_pi_sub] at this
    have := this.trans_lt h
    rw [div_lt_div_iff_of_pos_right hl] at this
    exact Or.inr ⟨by linarith, hs.2⟩

private lemma integrable_of_wave {l v : ℝ} (hl : 0 < l) {F : ℝ → ℝ → ℝ}
    (hF : Continuous fun s => F (wave l s) (wave l (s - v))) (h0 : F 0 0 = 0) :
    Integrable fun s => F (wave l s) (wave l (s - v)) := by
  refine hF.integrable_of_hasCompactSupport (HasCompactSupport.intro
    ((isCompact_Icc (a := 0) (b := l)).union (isCompact_Icc (a := v) (b := v + l))) fun s hs => ?_)
  have h1 : s ∉ Ioo 0 l := fun h => hs (Or.inl (Ioo_subset_Icc_self h))
  have h2 : s - v ∉ Ioo 0 l := fun h => hs (Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩)
  simp only [wave_of_notMem hl h1, wave_of_notMem hl h2, h0]

private lemma integral_wave_sq {l : ℝ} (hl : 0 < l) : ∫ s, wave l s ^ 2 = l / 2 := by
  have h : ∀ s ∉ Ioc 0 l, wave l s ^ 2 = 0 := fun s hs => by
    rw [wave_of_notMem hl fun h => hs (Ioo_subset_Ioc_self h), sq, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h, ← intervalIntegral.integral_of_le hl.le]
  have h' : ∫ s in (0 : ℝ)..l, wave l s ^ 2 = ∫ s in (0 : ℝ)..l, sin (π / l * s) ^ 2 := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hl.le] at hs
    simp only [wave_of_mem hs]
  rw [h', intervalIntegral.integral_comp_mul_left (fun x => sin x ^ 2) (by positivity),
    mul_zero, div_mul_cancel₀ _ hl.ne', integral_sin_sq]
  simp only [sin_zero, zero_mul, sin_pi, sub_self, zero_add, sub_zero, smul_eq_mul]
  field_simp

private lemma trig_ineq {x : ℝ} (hx : 0 ≤ x) (hxπ : x ≤ π) :
    π - (π - x) * cos x - sin x ≤ π * x ^ 2 / 2 := by
  set f : ℝ → ℝ := fun x => π * x ^ 2 / 2 - π + (π - x) * cos x + sin x with hf
  have hd : ∀ y, HasDerivAt f (π * y - (π - y) * sin y) y := by
    intro y
    have h := ((((hasDerivAt_pow 2 y).const_mul π).div_const 2).sub_const π).add
      (((hasDerivAt_id y).const_sub π).mul (hasDerivAt_cos y)) |>.add (hasDerivAt_sin y)
    refine h.congr_deriv ?_
    simp only [id_eq]; push_cast; ring
  have hmono : MonotoneOn f (Icc 0 π) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).hasDerivWithinAt) fun y hy => ?_
    have hy' := interior_subset hy
    have h1 : (π - y) * sin y ≤ (π - y) * y :=
      mul_le_mul_of_nonneg_left (sin_le hy'.1) (by linarith [hy'.2])
    nlinarith [hy'.1]
  have h := hmono ⟨le_rfl, pi_pos.le⟩ ⟨hx, hxπ⟩ hx
  have h0 : f 0 = 0 := by simp [hf]
  rw [h0] at h
  simp only [hf] at h
  linarith

/-- Autocorrelation of the half sine wave. -/
private lemma integral_wave_mul {l v : ℝ} (hl : 0 < l) (hv : 0 ≤ v) (hvl : v ≤ l) :
    ∫ s, wave l s * wave l (s - v) =
      (l - v) / 2 * cos (π / l * v) + sin (π / l * v) / (2 * (π / l)) := by
  set c := π / l with hc
  have hc0 : c ≠ 0 := by positivity
  have h : ∀ s ∉ Ioc v l, wave l s * wave l (s - v) = 0 := fun s hs => by
    rcases le_or_gt s v with h | h
    · rw [wave_of_notMem hl (s := s - v) fun h' => by linarith [h'.1], mul_zero]
    · have : l < s := not_le.1 fun h' => hs ⟨h, h'⟩
      rw [wave_of_notMem hl (s := s) fun h' => by linarith [h'.2], zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h, ← intervalIntegral.integral_of_le hvl]
  have h' : ∫ s in v..l, wave l s * wave l (s - v) =
      ∫ s in v..l, (cos (c * v) - cos (2 * c * s + -(c * v))) / 2 := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hvl] at hs
    rw [wave_of_mem ⟨hv.trans hs.1, hs.2⟩,
      wave_of_mem ⟨sub_nonneg.2 hs.1, by linarith [hs.2]⟩, ← hc,
      show c * v = c * s - c * (s - v) by ring,
      show 2 * c * s + -(c * s - c * (s - v)) = c * s + c * (s - v) by ring, cos_sub, cos_add]
    ring
  have hi : IntervalIntegrable (fun s => cos (2 * c * s + -(c * v))) volume v l :=
    (by fun_prop : Continuous fun s => cos (2 * c * s + -(c * v))).intervalIntegrable _ _
  rw [h', intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const,
    intervalIntegral.integral_comp_mul_add cos (by positivity : 2 * c ≠ 0), integral_cos]
  have h1 : 2 * c * l + -(c * v) = 2 * π - c * v := by rw [hc]; field_simp; ring
  have h2 : 2 * c * v + -(c * v) = c * v := by ring
  rw [h1, h2, sin_two_pi_sub]
  simp only [smul_eq_mul]
  field_simp
  ring

private lemma integral_wave_diff_of_nonneg {l v : ℝ} (hl : 0 < l) (hv : 0 ≤ v) :
    ∫ s, (wave l s - wave l (s - v)) ^ 2 ≤ v ^ 2 * π ^ 2 / (2 * l) := by
  have h1 : Integrable fun s => wave l s ^ 2 :=
    integrable_of_wave (v := 0) hl (F := fun x _ => x ^ 2) ((continuous_wave l).pow 2) (by simp)
  have h2 := h1.comp_sub_right v
  have h3 : Integrable fun s => wave l s * wave l (s - v) := by
    refine integrable_of_wave hl (F := fun x y => x * y) ?_ (mul_zero _)
    exact (continuous_wave l).mul ((continuous_wave l).comp (continuous_id.sub continuous_const))
  have heq : ∫ s, (wave l s - wave l (s - v)) ^ 2 =
      l - 2 * ∫ s, wave l s * wave l (s - v) := by
    have : (fun s => (wave l s - wave l (s - v)) ^ 2) = fun s =>
        (wave l s ^ 2 + wave l (s - v) ^ 2) - 2 * (wave l s * wave l (s - v)) := by
      funext s; ring
    have h4 : ∫ s, (wave l s ^ 2 + wave l (s - v) ^ 2) = l := by
      rw [integral_add h1 h2, integral_sub_right_eq_self (fun s => wave l s ^ 2),
        integral_wave_sq hl, add_halves]
    have h5 : Integrable fun s => wave l s ^ 2 + wave l (s - v) ^ 2 := h1.add h2
    rw [this, integral_sub h5 (h3.const_mul 2), h4, integral_const_mul]
  rw [heq]
  rcases le_or_gt v l with hvl | hvl
  · rw [integral_wave_mul hl hv hvl]
    set x := π / l * v with hx
    have hxπ : x ≤ π := by
      rw [hx, div_mul_eq_mul_div, div_le_iff₀ hl]
      exact mul_le_mul_of_nonneg_left hvl pi_pos.le
    have hvx : v = l * x / π := by rw [hx]; field_simp
    have key := mul_le_mul_of_nonneg_left (trig_ineq (by positivity) hxπ)
      (by positivity : 0 ≤ l / π)
    calc l - 2 * ((l - v) / 2 * cos x + sin x / (2 * (π / l)))
        = l / π * (π - (π - x) * cos x - sin x) := by rw [hvx]; field_simp; ring
      _ ≤ l / π * (π * x ^ 2 / 2) := key
      _ = v ^ 2 * π ^ 2 / (2 * l) := by rw [hvx]; field_simp
  · have h0 : ∀ s, wave l s * wave l (s - v) = 0 := fun s => by
      by_cases hs : s ∈ Ioo 0 l
      · rw [wave_of_notMem hl (s := s - v) fun h => by linarith [h.1, hs.2], mul_zero]
      · rw [wave_of_notMem hl hs, zero_mul]
    simp only [h0, integral_zero, mul_zero, sub_zero]
    rw [le_div_iff₀ (by positivity)]
    have h6 : l ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hl.le hvl.le 2
    have h7 : (2 : ℝ) ≤ π ^ 2 := by nlinarith [two_le_pi]
    nlinarith [mul_le_mul h6 h7 zero_le_two (sq_nonneg v)]

private lemma integral_wave_diff {l : ℝ} (hl : 0 < l) (v : ℝ) :
    ∫ s, (wave l s - wave l (s - v)) ^ 2 ≤ v ^ 2 * π ^ 2 / (2 * l) := by
  rcases le_total 0 v with hv | hv
  · exact integral_wave_diff_of_nonneg hl hv
  have h := integral_wave_diff_of_nonneg hl (neg_nonneg.2 hv)
  rw [neg_sq] at h
  refine le_of_eq_of_le ?_ h
  rw [← integral_sub_right_eq_self (fun s => (wave l s - wave l (s - -v)) ^ 2) v]
  congr 1 with s
  rw [show s - v - -v = s by ring, sub_sq_comm]

/-- The defect of the test functions for a relative shift `v`. -/
private noncomputable def defect (p q l v : ℝ) : ℝ := ∫ s, gap p q (wave l s) (wave l (s - v))

private lemma continuous_gap_wave {p q : ℝ} (hpq : p.HolderConjugate q) (l : ℝ) :
    Continuous fun z : ℝ × ℝ => gap p q (wave l z.2) (wave l (z.2 - z.1)) := by
  have h1 : Continuous fun z : ℝ × ℝ => wave l z.2 := (continuous_wave l).comp continuous_snd
  have h2 : Continuous fun z : ℝ × ℝ => wave l (z.2 - z.1) :=
    (continuous_wave l).comp (continuous_snd.sub continuous_fst)
  have h3 := h1.rpow_const (p := 2 / q) fun _ => Or.inr (div_nonneg zero_le_two hpq.symm.nonneg)
  have h4 := h2.rpow_const (p := 2 / p) fun _ => Or.inr (div_nonneg zero_le_two hpq.nonneg)
  unfold gap
  fun_prop

private lemma integrable_gap_wave {p q l : ℝ} (hpq : p.HolderConjugate q) (hl : 0 < l) (v : ℝ) :
    Integrable fun s => gap p q (wave l s) (wave l (s - v)) := by
  have h : Continuous fun s => gap p q (wave l s) (wave l (s - v)) :=
    (continuous_gap_wave hpq l).comp (f := fun s : ℝ => (v, s)) (by fun_prop)
  refine integrable_of_wave hl (F := gap p q) h ?_
  simp [gap, zero_rpow (div_ne_zero two_ne_zero hpq.symm.ne_zero)]

private lemma defect_nonneg {p q l : ℝ} (hpq : p.HolderConjugate q) (hl : 0 < l) (v : ℝ) :
    0 ≤ defect p q l v :=
  integral_nonneg fun _ => gap_nonneg hpq (wave_nonneg hl _) (wave_nonneg hl _)

private lemma measurable_defect {p q : ℝ} (hpq : p.HolderConjugate q) (l : ℝ) :
    Measurable (defect p q l) :=
  ((continuous_gap_wave hpq l).stronglyMeasurable.integral_prod_right').measurable

private lemma defect_le_of_bound {p q l C : ℝ} (hpq : p.HolderConjugate q) (hl : 0 < l)
    (hC : 0 ≤ C) (h : ∀ s t, 0 ≤ s → 0 ≤ t → gap p q s t ≤ C * (s - t) ^ 2) (v : ℝ) :
    defect p q l v ≤ C * (v ^ 2 * π ^ 2 / (2 * l)) := by
  have hi : Integrable fun s => (wave l s - wave l (s - v)) ^ 2 := by
    refine integrable_of_wave hl (F := fun x y => (x - y) ^ 2) ?_ (by simp)
    exact ((continuous_wave l).sub
      ((continuous_wave l).comp (continuous_id.sub continuous_const))).pow 2
  calc defect p q l v ≤ ∫ s, C * (wave l s - wave l (s - v)) ^ 2 :=
        integral_mono (integrable_gap_wave hpq hl v) (hi.const_mul C)
          fun s => h _ _ (wave_nonneg hl _) (wave_nonneg hl _)
    _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_wave_diff hl v) hC

private lemma defect_le_near {p q l C K ρ : ℝ} (hpq : p.HolderConjugate q) (hl : 0 < l)
    (hρ : 0 < ρ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (h : ∀ s t, 0 ≤ s → 0 ≤ t → gap p q s t ≤ C * (s - t) ^ 2 ∧
      (|s - t| ≤ ρ * max s t → gap p q s t ≤ K * (s - t) ^ 2)) (v : ℝ) :
    defect p q l v ≤ K * (v ^ 2 * π ^ 2 / (2 * l)) +
      C * (π / l * |v|) ^ 2 * (2 * π * |v| / ρ) := by
  set r := π * |v| / (2 * ρ) with hr
  have hr0 : 0 ≤ r := by positivity
  set A := Ioo 0 r ∪ Ioo (l - r) l with hA
  set E := A ∪ (fun s => s + -v) ⁻¹' A with hE
  have hAm : MeasurableSet A := measurableSet_Ioo.union measurableSet_Ioo
  have hEm : MeasurableSet E := hAm.union (hAm.preimage (measurable_add_const _))
  have hAv : volume A ≤ ENNReal.ofReal (2 * r) := by
    refine (measure_union_le _ _).trans_eq ?_
    rw [Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_sub_cancel, two_mul,
      ENNReal.ofReal_add hr0 hr0]
  have hEv : volume E ≤ ENNReal.ofReal (4 * r) := by
    refine (measure_union_le _ _).trans ?_
    rw [measure_preimage_add_right, show 4 * r = 2 * r + 2 * r by ring,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add hAv hAv
  have hEr : volume.real E ≤ 2 * π * |v| / ρ := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hEv.trans_eq ?_)
    rw [hr]; congr 1; field_simp; ring
  have hi : Integrable fun s => (wave l s - wave l (s - v)) ^ 2 := by
    refine integrable_of_wave hl (F := fun x y => (x - y) ^ 2) ?_ (by simp)
    exact ((continuous_wave l).sub
      ((continuous_wave l).comp (continuous_id.sub continuous_const))).pow 2
  have hi2 : Integrable (E.indicator fun _ => C * (π / l * |v|) ^ 2) :=
    (integrableOn_const (hEv.trans_lt ENNReal.ofReal_lt_top).ne).integrable_indicator hEm
  have hpt : ∀ s, gap p q (wave l s) (wave l (s - v)) ≤
      K * (wave l s - wave l (s - v)) ^ 2 + E.indicator (fun _ => C * (π / l * |v|) ^ 2) s := by
    intro s
    have hx := wave_nonneg hl s
    have hy := wave_nonneg hl (s - v)
    obtain ⟨hfar, hnear⟩ := h _ _ hx hy
    have hind : 0 ≤ E.indicator (fun _ => C * (π / l * |v|) ^ 2) s :=
      indicator_nonneg (fun _ _ => by positivity) _
    by_cases hc : |wave l s - wave l (s - v)| ≤ ρ * max (wave l s) (wave l (s - v))
    · exact (hnear hc).trans (le_add_of_nonneg_right hind)
    have hdiff : |wave l s - wave l (s - v)| ≤ π / l * |v| := by
      have := wave_sub_le hl s (s - v)
      rwa [sub_sub_cancel] at this
    have hmax : max (wave l s) (wave l (s - v)) < 2 * r / l := by
      have h1 := (not_le.1 hc).trans_le hdiff
      have h2 : ρ * (2 * r / l) = π / l * |v| := by rw [hr]; field_simp
      rw [← h2] at h1
      exact lt_of_mul_lt_mul_left h1 hρ.le
    have hsE : s ∈ E := by
      by_cases h1 : s ∈ Ioo 0 l
      · exact Or.inl (wave_small hl h1 ((le_max_left _ _).trans_lt hmax))
      by_cases h2 : s - v ∈ Ioo 0 l
      · refine Or.inr ?_
        rw [mem_preimage, ← sub_eq_add_neg]
        exact wave_small hl h2 ((le_max_right _ _).trans_lt hmax)
      exact absurd (by rw [wave_of_notMem hl h1, wave_of_notMem hl h2]; simp) hc
    rw [indicator_of_mem hsE]
    have hsq : (wave l s - wave l (s - v)) ^ 2 ≤ (π / l * |v|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    exact (hfar.trans (mul_le_mul_of_nonneg_left hsq hC)).trans
      (le_add_of_nonneg_left (mul_nonneg hK (sq_nonneg _)))
  have hi1 : Integrable fun s => K * (wave l s - wave l (s - v)) ^ 2 := hi.const_mul K
  have hsum : Integrable fun s => K * (wave l s - wave l (s - v)) ^ 2 +
      E.indicator (fun _ => C * (π / l * |v|) ^ 2) s := hi1.add hi2
  refine (integral_mono (integrable_gap_wave hpq hl v) hsum hpt).trans ?_
  rw [integral_add hi1 hi2, integral_const_mul, integral_indicator_const _ hEm, smul_eq_mul,
    mul_comm (volume.real E)]
  exact add_le_add (mul_le_mul_of_nonneg_left (integral_wave_diff hl v) hK)
    (mul_le_mul_of_nonneg_left hEr (by positivity))

private lemma defect_le_half {p q l : ℝ} (hpq : p.HolderConjugate q) (hl : 0 < l) (v : ℝ) :
    ∫ s, wave l s ^ (2 / q) * wave l (s - v) ^ (2 / p) = l / 2 - defect p q l v ∧
      0 ≤ ∫ s, wave l s ^ (2 / q) * wave l (s - v) ^ (2 / p) := by
  refine ⟨?_, integral_nonneg fun s =>
    mul_nonneg (rpow_nonneg (wave_nonneg hl _) _) (rpow_nonneg (wave_nonneg hl _) _)⟩
  have h1 : Integrable fun s => wave l s ^ 2 :=
    integrable_of_wave (v := 0) hl (F := fun x _ => x ^ 2) ((continuous_wave l).pow 2) (by simp)
  have h2 := h1.comp_sub_right v
  have h3 : Integrable fun s => wave l s ^ 2 / q + wave l (s - v) ^ 2 / p :=
    (h1.div_const q).add (h2.div_const p)
  have h4 : (fun s => wave l s ^ (2 / q) * wave l (s - v) ^ (2 / p)) = fun s =>
      wave l s ^ 2 / q + wave l (s - v) ^ 2 / p - gap p q (wave l s) (wave l (s - v)) := by
    funext s; unfold gap; ring
  rw [h4, integral_sub h3 (integrable_gap_wave hpq hl v),
    integral_add (h1.div_const q) (h2.div_const p), integral_div, integral_div,
    integral_sub_right_eq_self (fun s => wave l s ^ 2), integral_wave_sq hl]
  have h := hpq.inv_add_inv_eq_one
  unfold defect
  linear_combination (l / 2) * h

/-- The power of a shifted wave used as a test function. -/
private noncomputable def test (l r c y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (wave l (y - c) ^ r)

private lemma measurable_test (l c : ℝ) {r : ℝ} (hr : 0 ≤ r) : Measurable (test l r c) :=
  (((continuous_wave l).comp (continuous_id.sub continuous_const)).rpow_const
    fun _ => Or.inr hr).measurable.ennreal_ofReal

private lemma support_test {l r c L : ℝ} (hl : 0 < l) (hr : r ≠ 0) (hc : 0 ≤ c) (hcL : c + l ≤ L) :
    Function.support (test l r c) ⊆ Ioo 0 L := by
  intro y hy
  by_contra h
  have h' : y - c ∉ Ioo 0 l := fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩
  exact hy (by simp [test, wave_of_notMem hl h', zero_rpow hr])

private lemma lintegral_test_rpow {l r s c L : ℝ} (hl : 0 < l) (hrs : r * s = 2) (hr : r ≠ 0)
    (hs : 0 < s) (hc : 0 ≤ c) (hcL : c + l ≤ L) :
    ∫⁻ y in Ioo 0 L, test l r c y ^ s = ENNReal.ofReal (l / 2) := by
  have h : ∀ y, test l r c y ^ s = ENNReal.ofReal (wave l (y - c) ^ 2) := fun y => by
    rw [test, ENNReal.ofReal_rpow_of_nonneg (rpow_nonneg (wave_nonneg hl _) _) hs.le,
      ← rpow_mul (wave_nonneg hl _), hrs, rpow_two]
  have hsupp : Function.support (fun y => test l r c y ^ s) ⊆ Ioo 0 L := by
    refine fun y hy => support_test hl hr hc hcL fun h0 => hy ?_
    simp only [h0, ENNReal.zero_rpow_of_pos hs]
  have h1 : Integrable fun y => wave l y ^ 2 :=
    integrable_of_wave (v := 0) hl (F := fun x _ => x ^ 2) ((continuous_wave l).pow 2) (by simp)
  rw [setLIntegral_eq_of_support_subset hsupp]
  simp only [h]
  rw [← ofReal_integral_eq_lintegral_ofReal (h1.comp_sub_right c) (ae_of_all _ fun _ =>
    sq_nonneg _),
    integral_sub_right_eq_self (fun y => wave l y ^ 2), integral_wave_sq hl]

/-- The bilinear form of the convolution on the two test functions. -/
private lemma lintegral_form {p q l m x0 y0 : ℝ} {k : ℝ → ℝ} (hpq : p.HolderConjugate q)
    (hl : 0 < l) (hm : x0 - y0 = m) (hkm : Measurable k) :
    ∫⁻ x, test l (2 / q) x0 x * ∫⁻ y, ENNReal.ofReal (k (x - y)) * test l (2 / p) y0 y =
      ∫⁻ u, ENNReal.ofReal (k u) *
        ENNReal.ofReal (∫ s, wave l s ^ (2 / q) * wave l (s - (u - m)) ^ (2 / p)) := by
  have hf := measurable_test l y0 (div_nonneg zero_le_two hpq.nonneg)
  have hg := measurable_test l x0 (div_nonneg zero_le_two hpq.symm.nonneg)
  have h1 : ∀ x, test l (2 / q) x0 x * ∫⁻ y, ENNReal.ofReal (k (x - y)) * test l (2 / p) y0 y =
      ∫⁻ u, test l (2 / q) x0 x * (ENNReal.ofReal (k u) * test l (2 / p) y0 (x - u)) := by
    intro x
    rw [← lintegral_sub_left_eq_self _ x, lintegral_const_mul]
    · simp only [sub_sub_cancel]
    · exact hkm.ennreal_ofReal.mul (hf.comp (measurable_const.sub measurable_id))
  simp only [h1]
  rw [lintegral_lintegral_swap]
  swap
  · exact ((hg.comp measurable_fst).mul ((hkm.ennreal_ofReal.comp measurable_snd).mul
      (hf.comp (measurable_fst.sub measurable_snd)))).aemeasurable
  refine lintegral_congr fun u => ?_
  simp only [mul_left_comm _ (ENNReal.ofReal (k u))]
  have h2 : Measurable fun x => test l (2 / q) x0 x * test l (2 / p) y0 (x - u) :=
    hg.mul (hf.comp (measurable_id.sub measurable_const))
  rw [lintegral_const_mul _ h2, ← lintegral_add_right_eq_self _ x0]
  congr 1
  have h3 : ∀ s, test l (2 / q) x0 (s + x0) * test l (2 / p) y0 (s + x0 - u) =
      ENNReal.ofReal (wave l s ^ (2 / q) * wave l (s - (u - m)) ^ (2 / p)) := fun s => by
    rw [test, test, add_sub_cancel_right,
      show s + x0 - u - y0 = s - (u - m) by rw [← hm]; ring,
      ENNReal.ofReal_mul (rpow_nonneg (wave_nonneg hl _) _)]
  simp only [h3]
  refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun s =>
    mul_nonneg (rpow_nonneg (wave_nonneg hl _) _) (rpow_nonneg (wave_nonneg hl _) _))).symm
  refine integrable_of_wave hl (F := fun x y => x ^ (2 / q) * y ^ (2 / p)) ?_ ?_
  · have h4 := (continuous_wave l).rpow_const (p := 2 / q)
      fun _ => Or.inr (div_nonneg zero_le_two hpq.symm.nonneg)
    have h5 := ((continuous_wave l).comp (continuous_id.sub (continuous_const (y := u - m)))
      ).rpow_const (p := 2 / p) fun _ => Or.inr (div_nonneg zero_le_two hpq.nonneg)
    exact h4.mul h5
  · simp [zero_rpow (div_ne_zero two_ne_zero hpq.symm.ne_zero)]

/-- The lower bound obtained from the test functions at a fixed length. -/
private lemma le_convNorm_of_defect {p q L m : ℝ} {k : ℝ → ℝ} (hpq : p.HolderConjugate q)
    (hkm : Measurable k) (hk0 : ∀ u, 0 ≤ k u) (hk : Integrable k) (hl : 0 < L - |m|) :
    ENNReal.ofReal (mass k - 2 / (L - |m|) * ∫ u, k u * defect p q (L - |m|) (u - m)) ≤
      convNorm p k L := by
  set l := L - |m| with hldef
  set x0 := max m 0 with hx0
  set y0 := max (-m) 0 with hy0
  have hm : x0 - y0 = m := by
    rcases le_total 0 m with h | h
    · rw [hx0, hy0, max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
    · rw [hx0, hy0, max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
  have hx0L : x0 + l ≤ L := by
    have : x0 ≤ |m| := max_le (le_abs_self _) (abs_nonneg _)
    linarith
  have hy0L : y0 + l ≤ L := by
    have : y0 ≤ |m| := max_le (neg_le_abs _) (abs_nonneg _)
    linarith
  have ha : 2 / p ≠ 0 := div_ne_zero two_ne_zero hpq.ne_zero
  have hb : 2 / q ≠ 0 := div_ne_zero two_ne_zero hpq.symm.ne_zero
  have hf := lintegral_test_rpow (s := p) hl (div_mul_cancel₀ 2 hpq.ne_zero) ha hpq.pos
    (le_max_right (-m) 0) hy0L
  have hg := lintegral_test_rpow (s := q) hl (div_mul_cancel₀ 2 hpq.symm.ne_zero) hb hpq.symm.pos
    (le_max_right m 0) hx0L
  have hK : Measurable (Function.uncurry fun x y => k (x - y)) :=
    hkm.comp (measurable_fst.sub measurable_snd)
  have hmain := lintegral_le_opNorm (I := Ioo 0 L) (K := fun x y => k (x - y)) hpq
    hK
    (measurable_test l y0 (div_nonneg zero_le_two hpq.nonneg))
    (measurable_test l x0 (div_nonneg zero_le_two hpq.symm.nonneg))
    (by rw [hf]; exact ENNReal.ofReal_ne_top) (by rw [hg]; exact ENNReal.ofReal_ne_top)
  have hin : ∀ x, ∫⁻ y in Ioo 0 L, ENNReal.ofReal (k (x - y)) * test l (2 / p) y0 y =
      ∫⁻ y, ENNReal.ofReal (k (x - y)) * test l (2 / p) y0 y := fun x =>
    setLIntegral_eq_of_support_subset ((Function.support_mul_subset_right _ _).trans
      (support_test hl ha (le_max_right _ _) hy0L))
  simp only [hin] at hmain
  rw [hf, hg, setLIntegral_eq_of_support_subset ((Function.support_mul_subset_left _ _).trans
      (support_test hl hb (le_max_right _ _) hx0L)),
    lintegral_form hpq hl hm hkm, mul_assoc, ← ENNReal.rpow_add _ _
      (ENNReal.ofReal_pos.2 (half_pos hl)).ne' ENNReal.ofReal_ne_top, one_div, one_div,
    hpq.inv_add_inv_eq_one, ENNReal.rpow_one] at hmain
  have hE : Integrable fun u => k u * defect p q l (u - m) := by
    refine (hk.mul_const (l / 2)).mono' (hkm.mul ((measurable_defect hpq l).comp
      (measurable_id.sub_const m))).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    obtain ⟨h1, h2⟩ := defect_le_half hpq hl (u - m)
    rw [norm_mul, Real.norm_of_nonneg (hk0 u),
      Real.norm_of_nonneg (defect_nonneg hpq hl _)]
    exact mul_le_mul_of_nonneg_left (by linarith) (hk0 u)
  have hJ : (fun u => k u * ∫ s, wave l s ^ (2 / q) * wave l (s - (u - m)) ^ (2 / p)) =
      fun u => k u * (l / 2) - k u * defect p q l (u - m) := by
    funext u
    rw [(defect_le_half hpq hl (u - m)).1, mul_sub]
  have hJi : Integrable fun u =>
      k u * ∫ s, wave l s ^ (2 / q) * wave l (s - (u - m)) ^ (2 / p) := by
    rw [hJ]; exact (hk.mul_const _).sub hE
  simp only [← ENNReal.ofReal_mul (hk0 _)] at hmain
  rw [← ofReal_integral_eq_lintegral_ofReal hJi
      (ae_of_all _ fun u => mul_nonneg (hk0 u) (defect_le_half hpq hl (u - m)).2),
    hJ, integral_sub (hk.mul_const _) hE, integral_mul_const] at hmain
  have h := ENNReal.div_le_of_le_mul hmain
  rw [← ENNReal.ofReal_div_of_pos (half_pos hl)] at h
  refine le_of_eq_of_le (congrArg ENNReal.ofReal ?_) h
  unfold mass
  field_simp

/-- The first moment is integrable and the centred second moment is `spread k`. -/
private lemma integral_centred {k : ℝ → ℝ} (hkm : Measurable k) (hk0 : ∀ u, 0 ≤ k u)
    (hk : Integrable k) (hk2 : Integrable fun u => u ^ 2 * k u) (hM : 0 < mass k) :
    (Integrable fun u => k u * (u - (∫ t, t * k t) / mass k) ^ 2) ∧
      ∫ u, k u * (u - (∫ t, t * k t) / mass k) ^ 2 = spread k := by
  have h1 : Integrable fun u => u * k u := by
    refine (hk.add hk2).mono' (measurable_id.mul hkm).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hk0 u), Real.norm_eq_abs, Pi.add_apply,
      ← one_add_mul (u ^ 2)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]) (hk0 u)
  set m := (∫ t, t * k t) / mass k with hm
  have h : (fun u => k u * (u - m) ^ 2) =
      fun u => u ^ 2 * k u - 2 * m * (u * k u) + m ^ 2 * k u := by
    funext u; ring
  have h2 : Integrable fun u => u ^ 2 * k u - 2 * m * (u * k u) := hk2.sub (h1.const_mul _)
  refine ⟨h ▸ h2.add (hk.const_mul _), ?_⟩
  rw [h, integral_add h2 (hk.const_mul _), integral_sub hk2 (h1.const_mul _),
    integral_const_mul, integral_const_mul, spread, hm]
  have hM' := hM.ne'
  unfold mass at hM' ⊢
  field_simp
  ring

/-- The rescaled defect is asymptotically at most `2π² spread k / (p q)`. -/
private lemma eventually_defect_lt {p q m S ε : ℝ} {k : ℝ → ℝ} (hpq : p.HolderConjugate q)
    (hkm : Measurable k) (hk0 : ∀ u, 0 ≤ k u)
    (hi : Integrable fun u => k u * (u - m) ^ 2) (hS : ∫ u, k u * (u - m) ^ 2 = S) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∫ u, k u * (2 * l * defect p q l (u - m)) < 2 * π ^ 2 / (p * q) * S + ε := by
  have hS0 : 0 ≤ S := hS ▸ integral_nonneg fun u => mul_nonneg (hk0 u) (sq_nonneg _)
  set δ := ε / (π ^ 2 * S + 1) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨ρ, C0, hρ, hC0, hgap⟩ := gap_le hpq hδ
  set K := 2 / (p * q) + δ with hKdef
  have hK : 0 ≤ K := by
    have := hpq.pos
    have := hpq.symm.pos
    positivity
  set C := max C0 K with hCdef
  have hC : 0 ≤ C := le_max_of_le_left hC0
  have hgap' : ∀ s t, 0 ≤ s → 0 ≤ t → gap p q s t ≤ C * (s - t) ^ 2 ∧
      (|s - t| ≤ ρ * max s t → gap p q s t ≤ K * (s - t) ^ 2) := fun s t hs ht =>
    ⟨(hgap s t hs ht).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
      (hgap s t hs ht).2⟩
  set B := 4 * π ^ 3 * C / ρ with hBdef
  set G : ℝ → ℝ → ℝ := fun l u => k u *
    min (C * π ^ 2 * (u - m) ^ 2) (K * π ^ 2 * (u - m) ^ 2 + B * |u - m| ^ 3 / l) with hG
  have hG0 : ∀ l, 0 < l → ∀ u, 0 ≤ G l u := fun l hl u => by
    have : 0 ≤ B := by positivity
    exact mul_nonneg (hk0 u) (le_min (by positivity) (by positivity))
  have hGm : ∀ l, Measurable (G l) := fun l => by
    simp only [hG]; fun_prop
  have hGle : ∀ l, 0 < l → ∀ u, ‖G l u‖ ≤ C * π ^ 2 * (k u * (u - m) ^ 2) := fun l hl u => by
    rw [Real.norm_of_nonneg (hG0 l hl u), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hk0 u)
  have hlim : Tendsto (fun l => ∫ u, G l u) atTop
      (𝓝 (∫ u, K * π ^ 2 * (k u * (u - m) ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => C * π ^ 2 * (k u * (u - m) ^ 2))
      (Eventually.of_forall fun l => (hGm l).aestronglyMeasurable)
      ((eventually_gt_atTop 0).mono fun l hl => ae_of_all _ (hGle l hl))
      (hi.const_mul _) (ae_of_all _ fun u => ?_)
    have h : Tendsto (fun l => K * π ^ 2 * (u - m) ^ 2 + B * |u - m| ^ 3 / l) atTop
        (𝓝 (K * π ^ 2 * (u - m) ^ 2 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have h' := (tendsto_const_nhds (x := C * π ^ 2 * (u - m) ^ 2) (f := atTop)).min h
    rw [add_zero, min_eq_right (by gcongr; exact le_max_right _ _)] at h'
    rw [mul_left_comm]
    exact h'.const_mul (k u)
  have hlt : ∫ u, K * π ^ 2 * (k u * (u - m) ^ 2) < 2 * π ^ 2 / (p * q) * S + ε := by
    have h1 : δ * (π ^ 2 * S + 1) = ε := by rw [hδdef]; field_simp
    rw [integral_const_mul, hS, hKdef]
    have h2 : (2 / (p * q) + δ) * π ^ 2 * S = 2 * π ^ 2 / (p * q) * S + δ * (π ^ 2 * S) := by
      ring
    rw [h2]; nlinarith
  filter_upwards [hlim.eventually_lt_const hlt, eventually_gt_atTop 0] with l h hl
  refine lt_of_le_of_lt (integral_mono_of_nonneg (ae_of_all _ fun u => ?_)
    ((hi.const_mul (C * π ^ 2)).mono' (hGm l).aestronglyMeasurable (ae_of_all _ (hGle l hl)))
    (ae_of_all _ fun u => ?_)) h
  · exact mul_nonneg (hk0 u) (mul_nonneg (by positivity) (defect_nonneg hpq hl _))
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (hk0 u)
  · have := defect_le_of_bound hpq hl hC (fun s t hs ht => (hgap' s t hs ht).1) (u - m)
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    field_simp
  · have := defect_le_near hpq hl hρ hC hK hgap' (u - m)
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    rw [hBdef]; field_simp; ring

/-- Lower bound for the norm of a convolution operator on a long interval:
`convNorm p k L ≥ mass k - (2π² spread k / (p q) + ε) / L²` for all large `L`. -/
theorem eventually_le_convNorm {p q : ℝ} {k : ℝ → ℝ} (hpq : p.HolderConjugate q)
    (hkm : Measurable k) (hk0 : ∀ u, 0 ≤ k u) (hk : Integrable k)
    (hk2 : Integrable fun u => u ^ 2 * k u) (hM : 0 < mass k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ENNReal.ofReal
        (mass k - (2 * Real.pi ^ 2 / (p * q) * spread k + ε) / L ^ 2) ≤ convNorm p k L := by
  obtain ⟨hi, hS⟩ := integral_centred hkm hk0 hk hk2 hM
  set m := (∫ t, t * k t) / mass k
  set T := 2 * π ^ 2 / (p * q) * spread k with hT
  have hT0 : 0 ≤ T := by
    have := hpq.pos
    have := hpq.symm.pos
    have : 0 ≤ spread k := hS ▸ integral_nonneg fun u => mul_nonneg (hk0 u) (sq_nonneg _)
    positivity
  have hev := (tendsto_atTop_add_const_right atTop (-|m|) tendsto_id).eventually
    (eventually_defect_lt hpq hkm hk0 hi hS (half_pos hε))
  filter_upwards [hev, eventually_gt_atTop |m|, eventually_gt_atTop 0,
    eventually_ge_atTop (4 * (T + ε) * |m| / ε)] with L h hLm hL0 hLbig
  simp only [id_eq, ← sub_eq_add_neg, ← hT] at h
  have hl : 0 < L - |m| := sub_pos.2 hLm
  refine le_trans (ENNReal.ofReal_le_ofReal (sub_le_sub_left ?_ _))
    (le_convNorm_of_defect (m := m) hpq hkm hk0 hk hl)
  set l := L - |m| with hldef
  have heq : 2 / l * ∫ u, k u * defect p q l (u - m) =
      (∫ u, k u * (2 * l * defect p q l (u - m))) / l ^ 2 := by
    simp only [mul_left_comm (k _) (2 * l)]
    rw [integral_const_mul]; field_simp
  rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
  have hbig : 4 * (T + ε) * |m| ≤ L * ε := (div_le_iff₀ hε).1 hLbig
  have h1 : (T + ε / 2) * L ^ 2 ≤ (T + ε) * l ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_right hbig hL0.le
    have h3 : 0 ≤ (T + ε) * |m| ^ 2 := by positivity
    rw [hldef]
    linear_combination h2 / 2 + h3
  exact (mul_le_mul_of_nonneg_right h.le (sq_nonneg L)).trans h1

end HomogeneousSections
