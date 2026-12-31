module
public import problems.erdos_0983.lean.Rate
public import problems.erdos_0983.lean.phase.Scalar
@[expose] public section

namespace Erdos983Intermediate.Param
open Filter Real
open scoped Topology

theorem rateInverse_ge_one (a : ℝ) : 1≤rateInverse a := by
  by_cases ha : 0≤a
  · exact (rateInverse_spec ha).1
  · simp [rateInverse,ha]

theorem rateInverse_nonnegative (a : ℝ) : 0≤rateInverse a := by
  linarith [rateInverse_ge_one a]

theorem rateInverse_tendsto_atTop : Tendsto rateInverse atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro M
  let c := max 1 M
  have hc : 1≤c := le_max_left _ _
  have hr : 0≤rate c := rate_nonnegative hc
  filter_upwards [eventually_ge_atTop (rate c)] with a ha
  have H := rateInverse_strictMono.monotoneOn (show rate c ∈ Set.Ici 0 from hr)
    (show a∈Set.Ici 0 from hr.trans ha) ha
  rw [rateInverse_rate hc] at H
  exact (le_max_right _ _).trans H

theorem rateInverse_asymptotic : Tendsto (fun a : ℝ => rateInverse a/(a/log a)) atTop (𝓝 1) := by
  let c := rateInverse
  have hc : Tendsto c atTop atTop := rateInverse_tendsto_atTop
  have hlogc := Real.tendsto_log_atTop.comp hc
  have hclogc : Tendsto (fun a => c a * log (c a)) atTop atTop := by
    exact hc.atTop_mul_atTop₀ hlogc
  have hU : Tendsto (fun a => a/(c a*log (c a))) atTop (𝓝 1) := by
    have H := ((tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).sub hlogc.inv_tendsto_atTop).add
      hclogc.inv_tendsto_atTop
    have H' : Tendsto (fun a => 1-(log (c a))⁻¹ + (c a*log (c a))⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero,add_zero,Function.comp_def,Pi.inv_apply] using H
    apply H'.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ),hc.eventually_gt_atTop 1] with a ha hca
    have hpos : 0<c a := by linarith
    have hlog := Real.log_pos hca
    have heq : a = c a * log (c a) - c a + 1 := (rateInverse_spec ha).2.symm
    calc
      _ = (c a * log (c a) - c a + 1)/(c a * log (c a)) := by
        field_simp [hpos.ne',hlog.ne']
      _ = _ := by rw [heq.symm]
  have hlogU : Tendsto (fun a => log (a/(c a*log (c a)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp hU
  have hloglog : Tendsto (fun a => log (log (c a))/log (c a)) atTop (𝓝 0) := by
    have H : Tendsto (fun x : ℝ => log x/x) atTop (𝓝 0) := by
      simpa only [one_mul,add_zero,pow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa only [Function.comp_def] using H.comp hlogc
  have hlogratio : Tendsto (fun a => log a/log (c a)) atTop (𝓝 1) := by
    have H := ((hlogU.div_atTop hlogc).add hloglog).add (tendsto_const_nhds (x := (1:ℝ)) (f := atTop))
    have H' : Tendsto (fun a => log (a/(c a*log (c a)))/log (c a) + log (log (c a))/log (c a)+1)
        atTop (𝓝 1) := by
      simpa only [Function.comp_def,add_zero,zero_add] using H
    apply H'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),hc.eventually_gt_atTop 1] with a ha hc1
    have hc0 : 0<c a := by linarith
    have hlog := Real.log_pos hc1
    rw [Real.log_div ha.ne' (mul_pos hc0 hlog).ne',Real.log_mul hc0.ne' hlog.ne']
    field_simp [hlog.ne']
    ring
  have H := hlogratio.div hU one_ne_zero
  have H' : Tendsto (fun a => (log a/log (c a))/(a/(c a*log (c a)))) atTop (𝓝 1) := by
    convert H using 1
    norm_num
  apply H'.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),hc.eventually_gt_atTop 1] with a ha hca
  have ha0 : 0<a := by linarith
  have hc0 : 0<c a := by linarith
  have hlog := Real.log_pos hca
  have hloga := Real.log_pos ha
  change (log a/log (c a))/(a/(c a*log (c a))) = c a/(a/log a)
  field_simp [ha0.ne',hc0.ne',hlog.ne',hloga.ne']

/-- The intermediate shape and the large-shape scale agree asymptotically. -/
theorem phase_rateInverse_bridge {S : ℕ→ℝ}
    (hSL : Tendsto (fun n => S n/L n) atTop atTop) :
    Tendsto (fun n => L n*rateInverse (S n/L n)/(S n/log (S n/L n))) atTop (𝓝 1) := by
  have H := rateInverse_asymptotic.comp hSL
  apply H.congr'
  filter_upwards [L_tendsto.eventually_gt_atTop 0,
    hSL.eventually_gt_atTop 1,(phase_S_atTop hSL).eventually_gt_atTop 0] with n hl hsl hs
  have hlog := Real.log_pos hsl
  change rateInverse (S n/L n)/((S n/L n)/log (S n/L n)) = _
  field_simp [hl.ne',hs.ne',hlog.ne']

end Erdos983Intermediate.Param

namespace Erdos983Intermediate.Param
open Filter Real
open scoped Topology

noncomputable def combinedScale (n : ℕ) (S : ℝ) : ℝ :=
  max (L n*rateInverse (S/L n)) (4*S/log S)

/-- At large shapes the combined scale equals the phase scale asymptotically. -/
theorem combinedScale_large_bridge {S : ℕ→ℝ}
    (hSL : Tendsto (fun n => S n/L n) atTop atTop) :
    Tendsto (fun n => combinedScale n (S n)/phaseScale n (S n)) atTop (𝓝 1) := by
  have H := phase_rateInverse_bridge hSL
  have hS := phase_S_atTop hSL
  have hF := phaseScale_atTop hSL
  have hlogSL := Real.tendsto_log_atTop.comp hSL
  have hlogS := Real.tendsto_log_atTop.comp hS
  rw [Metric.tendsto_nhds] at H ⊢
  intro ε hε
  filter_upwards [H ε hε,L_tendsto.eventually_gt_atTop 0,
    hS.eventually_gt_atTop 0,hF.eventually_gt_atTop 0,
    hlogS.eventually_gt_atTop 0,hlogSL.eventually_gt_atTop 0] with n he hL hs hf hls hlsl
  let A := L n*rateInverse (S n/L n)
  let R := S n/log (S n/L n)
  let B := 4*S n/log (S n)
  let F := phaseScale n (S n)
  have hR : 0<R := div_pos hs hlsl
  have hf0 : 0<F := hf
  have hRF : R≤F := le_max_left _ _
  have hBF : B≤F := le_max_right _ _
  have he' : |A/R-1|<ε := by simpa only [Real.dist_eq] using he
  rw [abs_lt] at he'
  have hu : A < (1+ε)*R := by
    have H := (div_lt_iff₀ hR).mp (show A/R<1+ε by linarith [he'.2])
    exact H
  have hl : (1-ε)*R < A := by
    have H := (lt_div_iff₀ hR).mp (show 1-ε < A/R by linarith [he'.1])
    exact H
  have ht : max A B < (1+ε)*F := by
    apply max_lt
    · exact hu.trans_le (mul_le_mul_of_nonneg_left hRF (by positivity))
    · have h : F < (1+ε)*F := by nlinarith
      exact hBF.trans_lt h
  have hb : (1-ε)*F < max A B := by
    change (1-ε)*max R B < max A B
    by_cases h : R≤B
    · rw [max_eq_right h]
      have hp : 0<B := hR.trans_le h
      exact (show (1-ε)*B<B by nlinarith).trans_le (le_max_right _ _)
    · rw [max_eq_left (le_of_not_ge h)]
      exact hl.trans_le (le_max_left _ _)
  rw [Real.dist_eq,abs_lt]
  change -ε < max A B/F - 1 ∧ max A B/F - 1 < ε
  constructor
  · have H := (lt_div_iff₀ hf0).mpr hb
    linarith
  · have H := (div_lt_iff₀ hf0).mpr ht
    linarith

end Erdos983Intermediate.Param

namespace Erdos983Intermediate.Param
open Filter Real
open scoped Topology

/-- At each finite limiting shape, the combined scale divided by L tends to
the inverse rate. The sparse-regime assumption S→∞ suppresses the other term. -/
theorem combinedScale_finite_bridge {N : ℕ→ℕ} {S : ℕ→ℝ} {a : ℝ} (ha : 0≤a)
    (hN : Tendsto N atTop atTop) (hS : Tendsto S atTop atTop)
    (hSL : Tendsto (fun n => S n/L (N n)) atTop (𝓝 a)) :
    Tendsto (fun n => combinedScale (N n) (S n)/L (N n)) atTop (𝓝 (rateInverse a)) := by
  have hL := L_tendsto.comp hN
  have hSL' : Tendsto (fun n => S n/L (N n)) atTop (𝓝[Set.Ici 0] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hSL,?_⟩
    filter_upwards [hL.eventually_gt_atTop 0,hS.eventually_gt_atTop 0] with n hl hs
    exact div_nonneg hs.le hl.le
  have hInv : Tendsto (fun n => rateInverse (S n/L (N n))) atTop (𝓝 (rateInverse a)) :=
    (rateInverse_continuousOn a ha).tendsto.comp hSL'
  have hB := ((hSL.div_atTop (Real.tendsto_log_atTop.comp hS)).const_mul 4)
  have hB' : Tendsto (fun n => 4*((S n/L (N n))/log (S n))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using hB
  have H := hInv.max hB'
  rw [max_eq_left (rateInverse_nonnegative a)] at H
  apply H.congr'
  filter_upwards [hL.eventually_gt_atTop 0] with n hl
  change 0<L (N n) at hl
  rw [combinedScale, ← max_div_div_right hl.le]
  congr 1 <;> field_simp [hl.ne']

end Erdos983Intermediate.Param
