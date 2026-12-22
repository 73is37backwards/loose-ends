module

public import problems.steinerberger_support_radius.lean.Factor

@[expose] public section

open Metric Finset Filter Topology
namespace SteinerbergerSupport

/-- Reflect a point of the open upper half-plane across the real axis; fix the others. -/
noncomputable def low (w : ℂ) : ℂ := if 0 < w.im then starRingEnd ℂ w else w

theorem norm_low (w : ℂ) : ‖low w‖ = ‖w‖ := by
  unfold low; split_ifs <;> simp

theorem low_ne_zero {w : ℂ} (hw : w ≠ 0) : low w ≠ 0 := by
  rw [← norm_pos_iff, norm_low]; exact norm_pos_iff.mpr hw

theorem norm_one_sub_div_low (w : ℂ) (x : ℝ) : ‖1 - (x : ℂ) / low w‖ = ‖1 - (x : ℂ) / w‖ := by
  unfold low; split_ifs with h
  · rw [← Complex.norm_conj]; simp
  · rfl

theorem normSq_factor {w : ℂ} (hw : w ≠ 0) (e : ℝ) :
    ‖1 - (e : ℂ) * Complex.I / w‖ ^ 2 =
      1 - e * (2 * (w.im / ‖w‖ ^ 2)) + e ^ 2 * (1 / ‖w‖ ^ 2) := by
  have h1 : 1 - (e : ℂ) * Complex.I / w = (w - e * Complex.I) / w := by field_simp
  have hn : ‖w‖ ^ 2 ≠ 0 := by positivity
  have h2 : ‖w - e * Complex.I‖ ^ 2 = ‖w‖ ^ 2 - 2 * e * w.im + e ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  rw [h1, norm_div, div_pow, h2]; field_simp

theorem low_im (w : ℂ) : w.im / ‖w‖ ^ 2 - (low w).im / ‖low w‖ ^ 2 =
    2 * (max w.im 0 / ‖w‖ ^ 2) := by
  rw [norm_low]; unfold low; split_ifs with h
  · rw [max_eq_left h.le]; simp; ring
  · rw [max_eq_right (not_lt.mp h)]; simp

theorem hasDerivAt_prod_quad {n : ℕ} (b c : Fin n → ℝ) :
    HasDerivAt (fun e : ℝ => ∏ k, (1 - e * b k + e ^ 2 * c k)) (-∑ k, b k) 0 := by
  induction n with
  | zero => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | succ n ih =>
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ]
    have h1 : HasDerivAt (fun e : ℝ => 1 - e * b 0 + e ^ 2 * c 0) (-b 0) 0 := by
      have h2 := (((hasDerivAt_id (0 : ℝ)).mul_const (b 0)).const_sub 1).add
        (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (c 0))
      have h4 : -(1 * b 0) + ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * 1 * c 0 = -b 0 := by simp
      exact h4 ▸ h2
    have h3 := h1.mul (ih (fun k => b k.succ) (fun k => c k.succ))
    convert h3 using 1; simp; ring

theorem deriv_nonneg_of_nonneg {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0) (h0 : g 0 = 0)
    (h : ∀ e, 0 < e → 0 ≤ g e) : 0 ≤ d := by
  have h1 := (hasDerivAt_iff_tendsto_slope.mp hg).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hx))
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [slope_def_field, h0, sub_zero, sub_zero]
  exact div_nonneg (h e he) (le_of_lt he)

/-- Zeros in the open upper half-plane consume the available exponential type. -/
theorem Splits.budget {F G : ℂ → ℂ} {R : ℝ} {n : ℕ} {f : Fin n → ℂ} (h : Splits F R n f G)
    (hR : 0 < R) (hb : ∀ z, ‖F z‖ ≤ Real.exp |z.im|)
    (hpos : ∀ e : ℝ, 1 ≤ ‖F (e * Complex.I)‖) :
    ∑ k, max (f k).im 0 / ‖f k‖ ^ 2 ≤ 1 / 2 := by
  have hl : ∀ k, low (f k) ≠ 0 := fun k => low_ne_zero (h.2.1 k).1
  set Q : ℂ → ℂ := fun z => Complex.exp (z * Complex.I) * ((∏ k, (1 - z / low (f k))) * G z) with hQ
  have hPd : Differentiable ℂ fun z : ℂ => ∏ k, (1 - z / low (f k)) := by
    have := fun k => low_ne_zero (h.2.1 k).1
    fun_prop
  have hQd : Differentiable ℂ Q := by
    have := h.1
    exact (by fun_prop : Differentiable ℂ fun z : ℂ => Complex.exp (z * Complex.I)).mul
      (hPd.mul this)
  have hexp : ∀ z : ℂ, 0 ≤ z.im → ‖Complex.exp (z * Complex.I)‖ * ‖F z‖ ≤ 1 := by
    intro z hz
    rw [Complex.norm_exp]
    calc Real.exp (z * Complex.I).re * ‖F z‖ ≤ Real.exp (z * Complex.I).re * Real.exp |z.im| := by
          gcongr; exact hb z
      _ = 1 := by rw [← Real.exp_add, abs_of_nonneg hz]; simp
  have hreal : ∀ x : ℝ, ‖Q x‖ ≤ 1 := by
    intro x
    have h1 := hexp x (by simp)
    rw [h.2.2, norm_mul, norm_prod] at h1
    simp only [hQ, norm_mul, norm_prod, norm_one_sub_div_low]
    exact h1
  have hfar : ∀ z : ℂ, 0 ≤ z.im → 3 * R ≤ ‖z‖ → ‖Q z‖ ≤ 2 ^ n := by
    intro z hz hzR
    have h1 : ∀ k, ‖1 - z / low (f k)‖ ≤ 2 * ‖1 - z / f k‖ := by
      intro k
      have hk := (h.2.1 k).1
      have ht : 3 ≤ ‖z / f k‖ := by
        rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hk)]
        nlinarith [(h.2.1 k).2]
      have a1 : ‖1 - z / low (f k)‖ ≤ 1 + ‖z / f k‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_div, norm_low, ← norm_div]
      have a2 := norm_sub_norm_le (z / f k) 1
      rw [norm_sub_rev, norm_one] at a2
      linarith
    have h2 : ∏ k, ‖1 - z / low (f k)‖ ≤ 2 ^ n * ∏ k, ‖1 - z / f k‖ := by
      calc _ ≤ ∏ k, (2 * ‖1 - z / f k‖) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => h1 k)
        _ = _ := by rw [Finset.prod_mul_distrib]; simp
    have h3 := hexp z hz
    rw [h.2.2, norm_mul, norm_prod] at h3
    simp only [hQ, norm_mul, norm_prod]
    calc _ ≤ ‖Complex.exp (z * Complex.I)‖ * ((2 ^ n * ∏ k, ‖1 - z / f k‖) * ‖G z‖) := by gcongr
      _ = 2 ^ n * (‖Complex.exp (z * Complex.I)‖ * ((∏ k, ‖1 - z / f k‖) * ‖G z‖)) := by ring
      _ ≤ 2 ^ n * 1 := by gcongr
      _ = _ := by ring
  have hline : ∀ e : ℝ, 0 ≤ e → ‖Q (e * Complex.I)‖ ≤ 1 := by
    intro e he
    have key := PhragmenLindelof.right_half_plane_of_bounded_on_real (C := 1)
      (f := fun z => Q (z * Complex.I)) (z := (e : ℂ))
      (Differentiable.diffContOnCl (hQd.comp (by fun_prop)))
      ⟨1, by norm_num, 1, ?_⟩ ?_ ?_ (by simpa using he)
    · exact key
    · refine Asymptotics.IsBigO.of_bound (2 ^ n) ?_
      rw [Filter.eventually_inf_principal]
      have hbig : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, 3 * R ≤ ‖z‖ :=
        tendsto_norm_cobounded_atTop.eventually_ge_atTop _
      filter_upwards [hbig] with z hz hre
      have h1 := hfar (z * Complex.I) (by simpa using le_of_lt hre) (by simpa using hz)
      refine h1.trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : 1 ≤ Real.exp (1 * ‖z‖ ^ (1 : ℝ)) := Real.one_le_exp (by positivity)
      nlinarith [pow_pos (two_pos (α := ℝ)) n]
    · refine Filter.isBoundedUnder_of_eventually_le (a := (2 : ℝ) ^ n) ?_
      filter_upwards [eventually_ge_atTop (3 * R)] with x hx
      have hx0 : 0 ≤ x := by linarith
      exact hfar _ (by simpa using hx0) (by simpa [abs_of_nonneg hx0] using hx)
    · intro x
      have := hreal (-x)
      convert this using 2
      push_cast; rw [mul_assoc, Complex.I_mul_I]; simp
  have hineq : ∀ e : ℝ, 0 < e → Real.exp (-(2 * e)) *
      ∏ k, (1 - e * (2 * ((low (f k)).im / ‖low (f k)‖ ^ 2)) + e ^ 2 * (1 / ‖low (f k)‖ ^ 2)) ≤
      ∏ k, (1 - e * (2 * ((f k).im / ‖f k‖ ^ 2)) + e ^ 2 * (1 / ‖f k‖ ^ 2)) := by
    intro e he
    have h1 := hline e he.le
    have h2 := hpos e
    rw [h.2.2, norm_mul, norm_prod] at h2
    simp only [hQ, norm_mul, norm_prod] at h1
    have hE : ‖Complex.exp ((e : ℂ) * Complex.I * Complex.I)‖ = Real.exp (-e) := by
      rw [Complex.norm_exp, mul_assoc, Complex.I_mul_I]; simp
    rw [hE] at h1
    have hG : 0 < ‖G (e * Complex.I)‖ := by
      rcases (norm_nonneg (G (e * Complex.I))).eq_or_lt with h3 | h3
      · rw [← h3, mul_zero] at h2; linarith
      · exact h3
    have h4 : Real.exp (-e) * ∏ k, ‖1 - (e : ℂ) * Complex.I / low (f k)‖ ≤
        ∏ k, ‖1 - (e : ℂ) * Complex.I / f k‖ := by
      refine le_of_mul_le_mul_right ?_ hG
      calc _ = _ := mul_assoc _ _ _
        _ ≤ 1 := h1
        _ ≤ _ := h2
    have h5 := pow_le_pow_left₀ (by positivity) h4 2
    rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow, ← Real.exp_nat_mul] at h5
    simp only [normSq_factor (hl _), normSq_factor (h.2.1 _).1] at h5
    convert h5 using 3
    push_cast; ring
  have hE : HasDerivAt (fun e : ℝ => Real.exp (-(2 * e))) (-2) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul 2).neg).exp
    have h4 : Real.exp (-(2 * (0 : ℝ))) * -(2 * 1) = -2 := by simp
    exact h4 ▸ this
  have hd := (hasDerivAt_prod_quad (fun k => 2 * ((f k).im / ‖f k‖ ^ 2))
    (fun k => 1 / ‖f k‖ ^ 2)).sub (hE.mul (hasDerivAt_prod_quad
      (fun k => 2 * ((low (f k)).im / ‖low (f k)‖ ^ 2)) (fun k => 1 / ‖low (f k)‖ ^ 2)))
  have h6 := deriv_nonneg_of_nonneg hd (by simp) (fun e he => by simpa using hineq e he)
  have h7 : ∑ k, 2 * ((f k).im / ‖f k‖ ^ 2) - ∑ k, 2 * ((low (f k)).im / ‖low (f k)‖ ^ 2) =
      4 * ∑ k, max (f k).im 0 / ‖f k‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := low_im (f k); linarith
  simp at h6
  linarith

end SteinerbergerSupport
