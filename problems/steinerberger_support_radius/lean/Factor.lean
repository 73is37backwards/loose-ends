module

public import Mathlib

@[expose] public section

open Metric Finset
namespace SteinerbergerSupport

/-- `F` splits off the listed nonzero numbers of modulus at most `R` as zeros. -/
def Splits (F : ℂ → ℂ) (R : ℝ) (n : ℕ) (f : Fin n → ℂ) (G : ℂ → ℂ) : Prop :=
  Differentiable ℂ G ∧ (∀ k, f k ≠ 0 ∧ ‖f k‖ ≤ R) ∧ ∀ z, F z = (∏ k, (1 - z / f k)) * G z

variable {F G : ℂ → ℂ} {R : ℝ} {n : ℕ} {f : Fin n → ℂ}

theorem Splits.G_zero (h : Splits F R n f G) (h0 : F 0 = 1) : G 0 = 1 := by
  have := h.2.2 0
  simpa [h0] using this.symm

theorem factor_norm_ge {w z : ℂ} (hw : w ≠ 0) (hwR : ‖w‖ ≤ R) {c : ℝ} (hz : (c + 1) * R ≤ ‖z‖)
    (hc : 0 ≤ c) : c ≤ ‖1 - z / w‖ := by
  have h1 : c + 1 ≤ ‖z / w‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hw)]
    exact (mul_le_mul_of_nonneg_left hwR (by linarith)).trans hz
  have h2 := norm_sub_norm_le (z / w) 1
  rw [norm_sub_rev] at h2
  simp only [norm_one] at h2; linarith

theorem Splits.norm_G_le (h : Splits F R n f G) (hb : ∀ z, ‖F z‖ ≤ Real.exp ‖z‖) {c : ℝ}
    (hc : 0 < c) (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ (c + 1) * R) :
    ‖G z‖ ≤ Real.exp ((c + 1) * R) / c ^ n := by
  have hne : ((c + 1) * R) ≠ 0 := by positivity
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 ((c + 1) * R))
    isBounded_ball h.1.diffContOnCl ?_ ?_
  · intro w hw
    rw [frontier_ball _ hne, mem_sphere_zero_iff_norm] at hw
    have h1 : c ^ n ≤ ∏ k, ‖1 - w / f k‖ := by
      calc c ^ n = ∏ _k : Fin n, c := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hc.le)
          (fun k _ => factor_norm_ge (h.2.1 k).1 (h.2.1 k).2 hw.ge hc.le)
    rw [le_div_iff₀ (by positivity), mul_comm]
    calc c ^ n * ‖G w‖ ≤ (∏ k, ‖1 - w / f k‖) * ‖G w‖ := by gcongr
      _ = ‖F w‖ := by rw [h.2.2 w, norm_mul, norm_prod]
      _ ≤ _ := by rw [← hw]; exact hb w
  · rw [closure_ball _ hne, mem_closedBall_zero_iff]; exact hz

theorem exists_factor (hF : Differentiable ℂ F) (h0 : F 0 = 1)
    (hb : ∀ z, ‖F z‖ ≤ Real.exp ‖z‖) (hR : 0 < R) :
    ∃ n f G, Splits F R n f G ∧ ∀ z, ‖z‖ ≤ R → G z ≠ 0 := by
  by_contra! hcon
  have hall : ∀ n, ∃ f G, Splits F R n f G := by
    intro n
    induction n with
    | zero => exact ⟨Fin.elim0, F, hF, fun k => k.elim0, fun z => by simp⟩
    | succ n ih =>
      obtain ⟨f, G, h⟩ := ih
      obtain ⟨w, hwR, hw⟩ := hcon n f G h
      have hw0 : w ≠ 0 := by
        rintro rfl; rw [h.G_zero h0] at hw; exact one_ne_zero hw
      refine ⟨Fin.cons w f, fun z => -w * dslope G w z, ?_, ?_, ?_⟩
      · refine Differentiable.const_mul ?_ _
        have := (Complex.differentiableOn_dslope (f := G) (s := Set.univ) (c := w)
          Filter.univ_mem).mpr h.1.differentiableOn
        exact differentiableOn_univ.mp this
      · intro k; refine Fin.cases ⟨hw0, hwR⟩ (fun k => h.2.1 k) k
      · intro z
        have h1 : G z = (z - w) * dslope G w z := by
          have := sub_smul_dslope G w z
          rw [hw, sub_zero, smul_eq_mul] at this; exact this.symm
        rw [h.2.2 z, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [h1]; field_simp; ring
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.exp ((2 + 1) * R)) (one_lt_two (α := ℝ))
  obtain ⟨f, G, h⟩ := hall n
  have h1 := h.norm_G_le hb (c := 2) two_pos hR (z := 0) (by simp; positivity)
  rw [h.G_zero h0, norm_one, le_div_iff₀ (by positivity), one_mul] at h1
  linarith

/-- Second logarithmic derivative at the origin, with the error from the zero-free factor. -/
theorem Splits.second_deriv (h : Splits F R n f G) (h0 : F 0 = 1)
    (hb : ∀ z, ‖F z‖ ≤ Real.exp ‖z‖) (hR : 0 < R) (hG : ∀ z, ‖z‖ ≤ R → G z ≠ 0)
    (hF' : deriv F 0 = 0) :
    ‖deriv (deriv F) 0 + ∑ k, (1 : ℂ) / f k ^ 2‖ ≤ 32 / R := by
  have hGd := h.1
  have hG'd : Differentiable ℂ (deriv G) := hGd.deriv
  have hFd : Differentiable ℂ F := by
    rw [funext h.2.2]
    have : Differentiable ℂ fun z : ℂ => ∏ k, (1 - z / f k) := by fun_prop
    exact this.mul hGd
  have hmem : ∀ z ∈ ball (0 : ℂ) R, G z ≠ 0 := fun z hz => hG z (mem_ball_zero_iff.mp hz).le
  have hφ : DifferentiableOn ℂ (fun z => deriv G z / G z) (ball 0 R) :=
    hG'd.differentiableOn.div hGd.differentiableOn hmem
  obtain ⟨H, hH0, hH⟩ := hφ.isExactOn_ball.with_val_at 0 0
  have hexp : ∀ z ∈ ball (0 : ℂ) R, G z = Complex.exp (H z) := by
    have hd : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt (fun z => G z * Complex.exp (-H z)) 0 z := by
      intro z hz
      have h1 := (hGd z).hasDerivAt.mul ((hH z hz).neg.cexp)
      convert h1 using 1
      field_simp [hmem z hz]; ring
    intro z hz
    have hc := (convex_ball (0 : ℂ) R).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (f := fun z => G z * Complex.exp (-H z))
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen isOpen_ball hz]
        ext; simp [(hd z hz).deriv]) hz (mem_ball_self hR)
    simp only [hH0, h.G_zero h0, neg_zero, Complex.exp_zero, mul_one] at hc
    calc G z = G z * Complex.exp (-H z) * Complex.exp (H z) := by
          rw [mul_assoc, ← Complex.exp_add]; simp
      _ = _ := by rw [hc, one_mul]
  have hHd : DifferentiableOn ℂ H (ball 0 R) := fun z hz =>
    (hH z hz).differentiableAt.differentiableWithinAt
  have hre : Set.MapsTo H (ball 0 R) {z | z.re ≤ 2 * R} := by
    intro z hz
    have h1 := h.norm_G_le hb (c := 1) one_pos hR (z := z)
      (by have := mem_ball_zero_iff.mp hz; linarith)
    rw [hexp z hz, Complex.norm_exp, one_pow, div_one] at h1
    have := Real.exp_le_exp.mp h1
    change (H z).re ≤ 2 * R; linarith
  have hbound : ∀ z ∈ sphere (0 : ℂ) (R / 2), ‖H z‖ ≤ 4 * R := by
    intro z hz
    have hz' := mem_sphere_zero_iff_norm.mp hz
    have := Complex.borelCaratheodory_zero (M := 2 * R) (by positivity) hHd hre hR
      (z := z) (by rw [mem_ball_zero_iff]; linarith) hH0
    rw [hz'] at this
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  have hcl : DiffContOnCl ℂ H (ball 0 (R / 2)) := by
    refine DifferentiableOn.diffContOnCl (hHd.mono ?_)
    rw [closure_ball _ (by positivity)]
    exact closedBall_subset_ball (by linarith)
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by positivity) hcl hbound
  have hev : ∀ᶠ z in nhds (0 : ℂ), z ∈ ball (0 : ℂ) R := ball_mem_nhds 0 hR
  have hH2 : iteratedDeriv 2 H 0 = deriv (fun z => deriv G z / G z) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact Filter.EventuallyEq.deriv_eq (hev.mono fun z hz => (hH z hz).deriv)
  -- the logarithmic derivative of the whole product
  have hne : ∀ᶠ z in nhds (0 : ℂ), ∀ k, 1 - z / f k ≠ 0 := by
    rw [Filter.eventually_all]
    intro k
    have : ContinuousAt (fun z : ℂ => 1 - z / f k) 0 := by fun_prop
    exact this.eventually_ne (by simp)
  have hlog : ∀ᶠ z in nhds (0 : ℂ), deriv F z / F z =
      (∑ k, (-(1 / f k)) / (1 - z / f k)) + deriv G z / G z := by
    filter_upwards [hev, hne] with z hz hk
    have h1 : logDeriv F z =
        (∑ k, logDeriv (fun z : ℂ => 1 - z / f k) z) + logDeriv G z := by
      set P : ℂ → ℂ := fun z => ∏ k, (1 - z / f k) with hP
      have hPd : DifferentiableAt ℂ P z := by rw [hP]; fun_prop
      have hP0 : P z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hk k
      have hFP : F = P * G := funext h.2.2
      rw [hFP, logDeriv_mul z hP0 (hmem z hz) hPd (hGd z)]
      congr 1
      exact logDeriv_fun_prod (fun k _ => hk k) (fun k _ => by fun_prop)
    rw [logDeriv_apply] at h1
    rw [h1, logDeriv_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [logDeriv_apply]
    congr 1
    have : HasDerivAt (fun z : ℂ => 1 - z / f k) (-(1 / f k)) z := by
      simpa using ((hasDerivAt_id z).div_const (f k)).const_sub 1
    exact this.deriv
  have hL : deriv (fun z => deriv F z / F z) 0 = deriv (deriv F) 0 := by
    have := ((hFd.deriv 0).hasDerivAt).div ((hFd 0).hasDerivAt) (by rw [h0]; exact one_ne_zero)
    have h2 := this.deriv
    simp only [h0, hF'] at h2
    rw [mul_one, mul_zero, sub_zero, one_pow, div_one] at h2
    exact h2
  have hRt : deriv (fun z => (∑ k, (-(1 / f k)) / (1 - z / f k)) + deriv G z / G z) 0 =
      -∑ k, (1 : ℂ) / f k ^ 2 + deriv (fun z => deriv G z / G z) 0 := by
    have h1 : ∀ k, HasDerivAt (fun z : ℂ => (-(1 / f k)) / (1 - z / f k)) (-(1 / f k ^ 2)) 0 := by
      intro k
      have h2 : HasDerivAt (fun z : ℂ => 1 - z / f k) (-(1 / f k)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).div_const (f k)).const_sub 1
      have h3 := (hasDerivAt_const (0 : ℂ) (-(1 / f k))).div h2 (by simp)
      convert h3 using 1
      have := (h.2.1 k).1
      simp; field_simp
    have h4 := (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => h1 k).add
      ((hφ.differentiableAt (ball_mem_nhds 0 hR)).hasDerivAt)
    rw [← Finset.sum_neg_distrib]
    exact h4.deriv
  have key : deriv (deriv F) 0 + ∑ k, (1 : ℂ) / f k ^ 2 = iteratedDeriv 2 H 0 := by
    rw [← hL, Filter.EventuallyEq.deriv_eq hlog, hRt, hH2]; ring
  rw [key]
  refine hC.trans (le_of_eq ?_)
  simp [Nat.factorial]; field_simp; norm_num

end SteinerbergerSupport
