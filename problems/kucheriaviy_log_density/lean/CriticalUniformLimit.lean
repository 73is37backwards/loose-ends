module
public import problems.kucheriaviy_log_density.lean.CriticalUniform

@[expose] public section

namespace Kucheriaviy
noncomputable section
open Filter Finset
open scoped Topology

theorem oddWeight_nonneg {z : ℝ} (hz : 0≤z) (N : ℕ) : 0≤oddWeightSum z N := by
  unfold oddWeightSum
  exact sum_nonneg (fun _ _=>weight_nonneg hz _)

theorem actual_rank_tail_zero {C : ℝ} (hC : 0<C)
    (hbig : ∀ᶠ N : ℕ in atTop, oddWeightSum (5/2) N≤C*((dyad N:ℝ)+1)^3) :
    Tendsto (fun N : ℕ => (9/10:ℝ)^rankCut N * oddWeightSum (5/2) N/(dyad N:ℝ)^2) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (rank_tail_zero C hC.le)
  · exact Eventually.of_forall (fun N=>div_nonneg (mul_nonneg (by positivity) (oddWeight_nonneg (by norm_num) N)) (by positivity))
  · filter_upwards [hbig] with N hN
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hN (by positivity)

theorem critical_tilt_uniform {z : ℕ → ℝ} {a c C : ℝ} (hz : ∀ N,0<z N) (ha : Tendsto (criticalScale z) atTop (𝓝 a))
    (hO : Tendsto (fun N : ℕ => oddWeightSum 2 N/(dyad N:ℝ)^2) atTop (𝓝 c))
    (hC : 0<C) (hbig : ∀ᶠ N : ℕ in atTop, oddWeightSum (5/2) N≤C*((dyad N:ℝ)+1)^3) :
    ∀ ε>0, ∀ᶠ N : ℕ in atTop, ∀ X≤N, |oddWeightSum (z N) X/(dyad N:ℝ)^2-oddWeightSum 2 X/(dyad N:ℝ)^2|≤ε := by
  intro ε hε
  have hzlim := critical_z_tends_two hz ha
  have hrank := critical_rank_power hz ha
  have hdelta : Tendsto (fun N => |(z N/2)^rankCut N-1|) atTop (𝓝 0) := by
    have h := hrank.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
    simpa using h.abs
  have herr := (hdelta.mul hO).add ((actual_rank_tail_zero hC hbig).const_mul 2)
  simp only [zero_mul,mul_zero,add_zero] at herr
  filter_upwards [(tendsto_order.1 hzlim).2 (9/4) (by norm_num), (tendsto_order.1 herr).2 ε hε] with N hN he X hX
  have ht := odd_tilt_finite (hz N).le hN.le (k:=rankCut N) hX
  rw [←sub_div,abs_div,abs_of_nonneg (by positivity : 0≤(dyad N:ℝ)^2)]
  calc
    _≤ (|(z N/2)^rankCut N-1| *oddWeightSum 2 N+2*(9/10:ℝ)^rankCut N*oddWeightSum (5/2) N)/(dyad N:ℝ)^2 := div_le_div_of_nonneg_right ht (by positivity)
    _= |(z N/2)^rankCut N-1| *(oddWeightSum 2 N/(dyad N:ℝ)^2)+2*((9/10:ℝ)^rankCut N*oddWeightSum (5/2) N/(dyad N:ℝ)^2) := by ring
    _≤ε := he.le

/-- A fixed pointwise asymptotic f(X)∼c(log₂ X)^2 becomes a uniform
absolute error over all X≤N when normalized by (log₂ N)^2. No hidden
interchange of a varying argument and a limit is needed. -/
theorem fixed_dyad_profile {f : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto (fun N : ℕ => f N/(dyad N:ℝ)^2) atTop (𝓝 c)) :
    ∀ ε>0, ∀ᶠ N : ℕ in atTop, ∀ X≤N, |f X/(dyad N:ℝ)^2-c*((dyad X:ℝ)/(dyad N:ℝ))^2|≤ε := by
  intro ε hε
  obtain ⟨B,hB⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hf ε hε)
  let B' := max B 2
  let C := ∑ x∈range B', |f x-c*(dyad x:ℝ)^2|
  have hC0 : 0≤C := sum_nonneg (fun _ _=>abs_nonneg _)
  have hsmall : Tendsto (fun N : ℕ => C/(dyad N:ℝ)^2) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp dyad_cast_atTop).pow 2
    have hh := h.const_mul C
    simpa [div_eq_mul_inv,inv_pow] using hh
  filter_upwards [(tendsto_order.1 hsmall).2 ε hε,dyad_atTop.eventually (eventually_gt_atTop (0:ℕ))] with N hN hK X hXN
  have hK0 : (dyad N:ℝ)≠0 := by exact_mod_cast hK.ne'
  by_cases hX : B'≤X
  · have hB0 : B≤X := (le_max_left _ _).trans hX
    have hX2 : 2≤X := (le_max_right _ _).trans hX
    have hXK : 0<dyad X := Nat.log_pos (by decide : 1<2) hX2
    have hX0 : (dyad X:ℝ)≠0 := by exact_mod_cast hXK.ne'
    have hr : 0≤(dyad X:ℝ)/(dyad N:ℝ) := by positivity
    have hr1 : (dyad X:ℝ)/(dyad N:ℝ)≤1 := (div_le_one (by positivity)).2 (by exact_mod_cast Nat.log_mono_right hXN)
    have hb := hB X hB0
    rw [Real.dist_eq] at hb
    have he : f X/(dyad N:ℝ)^2-c*((dyad X:ℝ)/(dyad N:ℝ))^2 = (f X/(dyad X:ℝ)^2-c)*((dyad X:ℝ)/(dyad N:ℝ))^2 := by
      field_simp [hK0,hX0]
    rw [he,abs_mul,abs_of_nonneg (show 0≤((dyad X:ℝ)/(dyad N:ℝ))^2 by positivity)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr hr1)).trans hb.le
  · have hx : X∈range B' := mem_range.mpr (lt_of_not_ge hX)
    have hCX : |f X-c*(dyad X:ℝ)^2|≤C := by
      unfold C
      exact single_le_sum (f:=fun x=>|f x-c*(dyad x:ℝ)^2|) (fun _ _=>abs_nonneg _) hx
    have he : f X/(dyad N:ℝ)^2-c*((dyad X:ℝ)/(dyad N:ℝ))^2 = (f X-c*(dyad X:ℝ)^2)/(dyad N:ℝ)^2 := by ring
    rw [he,abs_div,abs_of_nonneg (by positivity : 0≤(dyad N:ℝ)^2)]
    exact (div_le_div_of_nonneg_right hCX (by positivity)).trans hN.le

theorem critical_odd_profile {z : ℕ → ℝ} {a c C : ℝ} (hz : ∀ N,0<z N) (ha : Tendsto (criticalScale z) atTop (𝓝 a))
    (hO : Tendsto (fun N : ℕ => oddWeightSum 2 N/(dyad N:ℝ)^2) atTop (𝓝 c))
    (hC : 0<C) (hbig : ∀ᶠ N : ℕ in atTop, oddWeightSum (5/2) N≤C*((dyad N:ℝ)+1)^3) :
    ∀ ε>0, ∀ᶠ N : ℕ in atTop, ∀ X≤N, |oddWeightSum (z N) X/(dyad N:ℝ)^2-c*((dyad X:ℝ)/(dyad N:ℝ))^2|≤ε := by
  intro ε hε
  filter_upwards [critical_tilt_uniform hz ha hO hC hbig (ε/2) (by linarith),fixed_dyad_profile hO (ε/2) (by linarith)] with N h₁ h₂ X hX
  have h := abs_add_le (oddWeightSum (z N) X/(dyad N:ℝ)^2-oddWeightSum 2 X/(dyad N:ℝ)^2)
    (oddWeightSum 2 X/(dyad N:ℝ)^2-c*((dyad X:ℝ)/(dyad N:ℝ))^2)
  have h₁' := h₁ X hX
  have h₂' := h₂ X hX
  rw [sub_add_sub_cancel] at h
  linarith

end
end Kucheriaviy
