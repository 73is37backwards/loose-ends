module

public import Mathlib

@[expose] public section

namespace SteinerbergerSupport

open Complex Real Metric MeromorphicOn

theorem integral_abs_sin_zero_two_pi : ∫ θ in (0:ℝ)..2 * π, |Real.sin θ| = 4 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun θ => |Real.sin θ|) MeasureTheory.volume a b :=
    fun a b => (Real.continuous_sin.abs).intervalIntegrable a b
  have h1 : ∫ θ in (0:ℝ)..π, |Real.sin θ| = 2 := by
    rw [intervalIntegral.integral_congr (g := Real.sin), integral_sin]
    · norm_num
    · intro x hx
      rw [Set.uIcc_of_le Real.pi_pos.le] at hx
      exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hx)
  have h2 : ∫ θ in π..2 * π, |Real.sin θ| = 2 := by
    have := intervalIntegral.integral_comp_add_right (a := 0) (b := π)
      (fun θ => |Real.sin θ|) π
    simp only [Real.sin_add_pi, abs_neg, zero_add] at this
    rw [two_mul, ← this, h1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 π) (hi π (2 * π)), h1, h2]
  norm_num

/-- Jensen's formula bounds the density of real zeros. For the circle this is Schubr's bound
(doi:10.5281/zenodo.25077002, inequality (2.1)). -/
theorem jensen_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : F 0 = 1) {r T : ℝ}
    (hr : 0 ≤ r) (hT : 0 < T) (hb : ∀ z, ‖F z‖ ≤ Real.exp (r * |z.im|)) (A : Finset ℝ)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ T) (hz : ∀ a ∈ A, F a = 0 ∧ F (-(a : ℂ)) = 0) :
    Real.pi * ∑ a ∈ A, Real.log (T / a) ≤ r * T := by
  classical
  have han : ∀ z, AnalyticAt ℂ F z := fun z => hF.analyticAt z
  have hanU : AnalyticOnNhd ℂ F Set.univ := fun z _ => han z
  have hanB : AnalyticOnNhd ℂ F (closedBall 0 |T|) := fun z _ => han z
  have htop : ∀ z, analyticOrderAt F z ≠ ⊤ := by
    intro z
    refine hanU.analyticOrderAt_ne_top_of_isPreconnected (x := 0) isPreconnected_univ
      (Set.mem_univ _) (Set.mem_univ _) ?_
    rw [(han 0).analyticOrderAt_eq_zero.mpr (by simp [h0])]
    exact ENat.zero_ne_top
  set D := divisor F (closedBall (0:ℂ) |T|) with hD
  have hDnn : ∀ u, 0 ≤ D u := fun u => hanB.divisor_nonneg u
  have jensen := hanB.circleAverage_log_norm (by simp [h0])
  rw [h0, norm_one, Real.log_one, add_zero, ← hD] at jensen
  -- upper bound on the circle average
  have hupper : circleAverage (fun x ↦ Real.log ‖F x‖) 0 T ≤ 2 * r * T / π := by
    have hcont : Continuous fun z : ℂ => r * |z.im| := by fun_prop
    have h1 : circleAverage (fun x ↦ Real.log ‖F x‖) 0 T
        ≤ circleAverage (fun z : ℂ => r * |z.im|) 0 T := by
      apply circleAverage_mono
      · exact MeromorphicOn.circleIntegrable_log_norm (fun z _ => (han z).meromorphicAt)
      · exact hcont.continuousOn.circleIntegrable'
      · intro z _
        rcases eq_or_ne (F z) 0 with h | h
        · simp only [h, norm_zero, Real.log_zero]
          positivity
        · exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr h)).mpr (hb z)
    have h2 : circleAverage (fun z : ℂ => r * |z.im|) 0 T = 2 * r * T / π := by
      have : ∀ θ : ℝ, r * |(circleMap 0 T θ).im| = r * T * |Real.sin θ| := by
        intro θ
        have : (circleMap 0 T θ).im = T * Real.sin θ := by
          simp [circleMap, Complex.exp_ofReal_mul_I_im]
        rw [this, abs_mul, abs_of_pos hT]; ring
      simp only [circleAverage, this, intervalIntegral.integral_const_mul,
        integral_abs_sin_zero_two_pi, smul_eq_mul]
      field_simp
      ring
    exact h1.trans h2.le
  -- lower bound from the zeros
  have hlower : 2 * ∑ a ∈ A, Real.log (T / a) ≤ ∑ᶠ u, D u * Real.log (T * ‖0 - u‖⁻¹) := by
    set f : ℂ → ℝ := fun u => D u * Real.log (T * ‖0 - u‖⁻¹) with hf
    have hfin : f.support.Finite :=
      (D.finiteSupport (isCompact_closedBall _ _)).subset fun u hu => by
        intro h
        apply hu
        simp [hf, h]
    have hfnn : ∀ u, 0 ≤ f u := by
      intro u
      by_cases hu : u ∈ closedBall (0:ℂ) |T|
      · rcases eq_or_ne u 0 with rfl | hu0
        · simp [hf]
        · refine mul_nonneg (by exact_mod_cast hDnn u) (Real.log_nonneg ?_)
          rw [mem_closedBall_zero_iff, abs_of_pos hT] at hu
          rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr hu0)]
          exact hu
      · simp [hf, D.apply_eq_zero_of_notMem hu]
    have hzero : ∀ u : ℂ, F u = 0 → ‖u‖ ≤ T → u ≠ 0 → Real.log (T / ‖u‖) ≤ f u := by
      intro u hu huT hu0
      have hmem : u ∈ closedBall (0:ℂ) |T| := by
        rwa [mem_closedBall_zero_iff, abs_of_pos hT]
      have h1 : 1 ≤ D u := by
        have hne : D u ≠ 0 := by
          rw [hD, hanB.divisor_apply hmem]
          have h3 : analyticOrderAt F u ≠ 0 := (han u).analyticOrderAt_ne_zero.mpr hu
          obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (htop u)
          rw [← hn] at h3 ⊢
          have : n ≠ 0 := by simpa using h3
          simpa using this
        have := hDnn u
        omega
      have hlog : 0 ≤ Real.log (T / ‖u‖) :=
        Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hu0)).mpr huT)
      simp only [hf, zero_sub, norm_neg, ← div_eq_mul_inv]
      exact le_mul_of_one_le_left hlog (by exact_mod_cast h1)
    set B : Finset ℂ := A.image (fun a : ℝ => (a:ℂ)) with hB
    set C : Finset ℂ := A.image (fun a : ℝ => -(a:ℂ)) with hC
    have hdisj : Disjoint B C := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb', h⟩ := Finset.mem_image.mp hx'
      have h' : -b = a := by exact_mod_cast h
      linarith [(hA a ha).1, (hA b hb').1]
    have hsumB : ∑ a ∈ A, Real.log (T / a) ≤ ∑ u ∈ B, f u := by
      rw [hB, Finset.sum_image (fun a _ b _ h => Complex.ofReal_injective h)]
      refine Finset.sum_le_sum fun a ha => ?_
      have hn : ‖(a:ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg (hA a ha).1.le]
      have := hzero a (hz a ha).1 (hn.le.trans (hA a ha).2)
        (by exact_mod_cast (hA a ha).1.ne')
      rwa [hn] at this
    have hsumC : ∑ a ∈ A, Real.log (T / a) ≤ ∑ u ∈ C, f u := by
      rw [hC, Finset.sum_image (fun a _ b _ h => Complex.ofReal_injective (neg_injective h))]
      refine Finset.sum_le_sum fun a ha => ?_
      have hn : ‖-(a:ℂ)‖ = a := by
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (hA a ha).1.le]
      have := hzero (-a) (hz a ha).2 (hn.le.trans (hA a ha).2)
        (neg_ne_zero.mpr (by exact_mod_cast (hA a ha).1.ne'))
      rwa [hn] at this
    have hle : ∑ u ∈ B ∪ C, f u ≤ ∑ᶠ u, f u := by
      rw [finsum_eq_sum_of_support_subset f (s := hfin.toFinset ∪ (B ∪ C)) (by
        intro u hu
        simp only [Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]
        exact Or.inl hu)]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        fun u _ _ => hfnn u
    rw [Finset.sum_union hdisj] at hle
    linarith
  rw [jensen] at hupper
  have h := hlower.trans hupper
  rw [le_div_iff₀ Real.pi_pos] at h
  linarith

end SteinerbergerSupport
