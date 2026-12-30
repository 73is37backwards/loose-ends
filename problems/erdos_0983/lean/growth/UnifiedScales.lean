module
public import problems.erdos_0983.lean.growth.UnifiedFiller
public import problems.erdos_0983.lean.growth.SharpExact
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

noncomputable def logScale (n:ℕ) (s:ℝ) : ℝ := max (log s) (s^2/X n/4)

theorem S_top_of_SL {S:ℕ→ℝ} (hSL:Tendsto (fun n=>S n/L n) atTop atTop) : Tendsto S atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ L_tendsto
  filter_upwards [hSL.eventually_ge_atTop 1,L_tendsto.eventually_gt_atTop 0] with n hn hL
  simpa using (le_div_iff₀ hL).mp hn

/-- The subcritical condition H/L→0 implies the previously proved power-scale regime. -/
theorem subcritical_H_logS {S:ℕ→ℝ} (hSL:Tendsto (fun n=>S n/L n) atTop atTop)
    (hHL:Tendsto (fun n=>H S n/L n) atTop (𝓝 0)) :
    Tendsto (fun n=>H S n/log (S n)) atTop (𝓝 0) := by
  have hS := S_top_of_SL hSL
  have hlog := Real.tendsto_log_atTop.comp hS
  have hupper : Tendsto (fun n=>4*(H S n/L n)+(log (S n))⁻¹) atTop (𝓝 0) := by
    simpa using (hHL.const_mul 4).add hlog.inv_tendsto_atTop
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [hS.eventually_gt_atTop 1,X_tendsto.eventually_gt_atTop 0] with n hs hx
    exact div_nonneg (by unfold H; positivity) (Real.log_pos hs).le
  · filter_upwards [hS.eventually_gt_atTop 1,X_tendsto.eventually_gt_atTop 0,L_tendsto.eventually_gt_atTop 0] with n hs hx hL
    have hlS := Real.log_pos hs
    have hh : 0<H S n := by unfold H; positivity
    by_cases h : L n/4≤log (S n)
    · have h1 : H S n/log (S n)≤H S n/(L n/4) := div_le_div_of_nonneg_left hh.le (by positivity) h
      have E : H S n/(L n/4)=4*(H S n/L n) := by ring
      rw [E] at h1
      exact h1.trans (le_add_of_nonneg_right (by positivity))
    · have hlogH : log (H S n)=2*log (S n)-L n := by
        unfold H L
        rw [Real.log_div (by positivity) hx.ne',Real.log_pow]
        norm_num
      have hH1 : H S n≤1 := by
        apply (Real.log_le_log_iff hh (by norm_num : (0:ℝ)<1)).mp
        rw [hlogH,Real.log_one]
        linarith
      have h1 := div_le_div_of_nonneg_right hH1 hlS.le
      rw [one_div] at h1
      exact h1.trans (le_add_of_nonneg_left (by positivity))

/-- In the subcritical regime the sharper prior unlogged result gives log f∼log S. -/
theorem subcritical_log_limit (hmert:Param.PublishedTwoSidedMertens) (k:ℕ→ℕ)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hSL:Tendsto (fun n=>Phase.S k n/L n) atTop atTop)
    (hHL:Tendsto (fun n=>H (Phase.S k) n/L n) atTop (𝓝 0)) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/log (Phase.S k n)) atTop (𝓝 1) := by
  let S := Phase.S k
  let F := fun n=>Phase.F (S n) (L n)
  have hS : Tendsto S atTop atTop := S_top_of_SL hSL
  have hlog : Tendsto (fun n=>log (S n)) atTop atTop := Real.tendsto_log_atTop.comp hS
  have hsmall := subcritical_H_logS hSL hHL
  have hS2 : Tendsto (fun n=>S n^2/(log (S n)*log n)) atTop (𝓝 0) := by
    apply hsmall.congr
    intro n
    unfold H X
    ring
  have hf := Phase.erdos_983_superpolylog hmert k hk hSL hS2
  change Tendsto (fun n=>(f (k n) n:ℝ)/F n) atTop (𝓝 1) at hf
  have hFbounds : ∀ᶠ n in atTop,4*S n/log (S n)≤F n ∧ F n≤4*S n ∧ 0<F n := by
    filter_upwards [hS.eventually_ge_atTop (exp 1),hSL.eventually_ge_atTop (exp 1)] with n hs hsl
    have hs0 : 0<S n := (Real.exp_pos 1).trans_le hs
    have hlogS : 1≤log (S n) := by simpa using Real.log_le_log (Real.exp_pos 1) hs
    have hlogSL : 1≤log (S n/L n) := by simpa using Real.log_le_log (Real.exp_pos 1) hsl
    have hR : Phase.R (S n) (L n)≤S n := div_le_self hs0.le hlogSL
    have h4 : 4*S n/log (S n)≤4*S n := div_le_self (by positivity) hlogS
    exact ⟨le_max_right _ _,max_le (hR.trans (by linarith)) h4,(show 0<4*S n/log (S n) by positivity).trans_le (le_max_right _ _)⟩
  have hloglog : Tendsto (fun n=>log (log (S n))/log (S n)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hlog).tendsto_div_nhds_zero
  have hconst := hlog.inv_tendsto_atTop.const_mul (log 4)
  have hup : Tendsto (fun n=>log (4*S n)/log (S n)) atTop (𝓝 1) := by
    apply (show Tendsto (fun n=>log 4*(log (S n))⁻¹+1) atTop (𝓝 1) by simpa using hconst.add (tendsto_const_nhds (x:=(1:ℝ)))).congr'
    filter_upwards [hS.eventually_gt_atTop 1] with n hs
    rw [Real.log_mul (by norm_num) (by linarith : S n≠0)]
    have hl := Real.log_pos hs
    field_simp [hl.ne']
  have hlo : Tendsto (fun n=>log (4*S n/log (S n))/log (S n)) atTop (𝓝 1) := by
    apply (show Tendsto (fun n=>log (4*S n)/log (S n)-log (log (S n))/log (S n)) atTop (𝓝 1) by simpa using hup.sub hloglog).congr'
    filter_upwards [hS.eventually_gt_atTop 1] with n hs
    have hl := Real.log_pos hs
    rw [Real.log_div (by positivity) hl.ne',sub_div]
  have hF : Tendsto (fun n=>log (F n)/log (S n)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
    · filter_upwards [hFbounds,hS.eventually_gt_atTop 1] with n hn hs
      have hs0 : 0<S n := zero_lt_one.trans hs
      have hl := Real.log_pos hs
      exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity : 0<4*S n/log (S n)) hn.1) hl.le
    · filter_upwards [hFbounds,hS.eventually_gt_atTop 1] with n hn hs
      exact div_le_div_of_nonneg_right (Real.log_le_log hn.2.2 hn.2.1) (Real.log_pos hs).le
  have hflog : Tendsto (fun n=>log ((f (k n) n:ℝ)/F n)) atTop (𝓝 (log 1)) := (Real.continuousAt_log (one_ne_zero : (1:ℝ)≠0)).tendsto.comp hf
  have htotal := hF.add (hflog.mul hlog.inv_tendsto_atTop)
  apply (show Tendsto (fun n=>log (F n)/log (S n)+log ((f (k n) n:ℝ)/F n)*(log (S n))⁻¹) atTop (𝓝 1) by simpa only [Real.log_one,zero_mul,add_zero,Pi.inv_apply] using htotal).congr'
  filter_upwards [hFbounds,hf.eventually_const_lt (show (0:ℝ)<1 by norm_num)] with n hn hf0
  have hfpos : 0<(f (k n) n:ℝ) := (div_pos_iff.mp hf0).elim And.left (fun h=>by linarith [hn.2.2,h.2])
  rw [Real.log_div hfpos.ne' hn.2.2.ne']
  ring

theorem critical_logS {S:ℕ→ℝ} {gamma:ℝ} (hg:0<gamma)
    (hSL:Tendsto (fun n=>S n/L n) atTop atTop)
    (hHL:Tendsto (fun n=>H S n/L n) atTop (𝓝 gamma)) :
    Tendsto (fun n=>log (S n)/L n) atTop (𝓝 (1/2)) := by
  have hS := S_top_of_SL hSL
  have hlog := (Real.continuousAt_log hg.ne').tendsto.comp hHL
  have h0 := hlog.mul L_tendsto.inv_tendsto_atTop
  have hLL : Tendsto (fun n=>log (L n)/L n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto L_tendsto).tendsto_div_nhds_zero
  have hlogH : Tendsto (fun n=>log (H S n)/L n) atTop (𝓝 0) := by
    apply (show Tendsto (fun n=>log (H S n/L n)*(L n)⁻¹+log (L n)/L n) atTop (𝓝 0) by simpa using h0.add hLL).congr'
    filter_upwards [hS.eventually_gt_atTop 0,L_tendsto.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hs hL hX
    have hh : 0<H S n := by unfold H; positivity
    rw [Real.log_div hh.ne' hL.ne']
    ring
  apply (show Tendsto (fun n=>(log (H S n)/L n+1)/2) atTop (𝓝 (1/2)) by simpa using (hlogH.add (tendsto_const_nhds (x:=(1:ℝ)))).div_const 2).congr'
  filter_upwards [hS.eventually_gt_atTop 0,L_tendsto.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hs hL hX
  have hlogH' : log (H S n)=2*log (S n)-L n := by
    unfold H L
    rw [Real.log_div (by positivity) hX.ne',Real.log_pow]
    norm_num
  rw [hlogH']
  field_simp [hL.ne']
  ring

theorem supercritical_logS {S:ℕ→ℝ}
    (hSL:Tendsto (fun n=>S n/L n) atTop atTop)
    (hSX:Tendsto (fun n=>S n/X n) atTop (𝓝 0))
    (hHL:Tendsto (fun n=>H S n/L n) atTop atTop) :
    Tendsto (fun n=>log (S n)/H S n) atTop (𝓝 0) := by
  have hS := S_top_of_SL hSL
  have hLH : Tendsto (fun n=>L n/H S n) atTop (𝓝 0) := by
    apply hHL.inv_tendsto_atTop.congr
    intro n; exact inv_div _ _
  apply squeeze_zero' ?_ ?_ hLH
  · filter_upwards [hS.eventually_gt_atTop 1,X_tendsto.eventually_gt_atTop 0] with n hs hx
    have hh : 0<H S n := by unfold H; positivity
    exact div_nonneg (Real.log_nonneg hs.le) hh.le
  · filter_upwards [hS.eventually_gt_atTop 1,X_tendsto.eventually_gt_atTop 0,hSX.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n hs hx hh
    have hH : 0<H S n := by unfold H; positivity
    have H1 := (div_lt_iff₀ hx).mp hh
    have H2 := Real.log_le_log (by linarith : 0<S n) (show S n≤X n by linarith)
    exact div_le_div_of_nonneg_right H2 hH.le

/-- All three limiting regimes of the unified logarithmic scale. -/
theorem logScale_subcritical {S:ℕ→ℝ} (hSL:Tendsto (fun n=>S n/L n) atTop atTop)
    (hHL:Tendsto (fun n=>H S n/L n) atTop (𝓝 0)) :
    Tendsto (fun n=>logScale n (S n)/log (S n)) atTop (𝓝 1) := by
  have hS := S_top_of_SL hSL
  have h1 : Tendsto (fun n=>log (S n)/log (S n)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hS.eventually_gt_atTop 1] with n hs
    rw [div_self (Real.log_pos hs).ne']
  have h2 := (subcritical_H_logS hSL hHL).div_const 4
  have H' := h1.max h2
  norm_num at H'
  apply H'.congr'
  filter_upwards [hS.eventually_gt_atTop 1] with n hs
  have E : H S n/log (S n)/4=(H S n/4)/log (S n) := by ring
  rw [E]
  exact max_div_div_right (Real.log_pos hs).le _ _

theorem logScale_critical {S:ℕ→ℝ} {gamma:ℝ} (hg:0<gamma)
    (hSL:Tendsto (fun n=>S n/L n) atTop atTop)
    (hHL:Tendsto (fun n=>H S n/L n) atTop (𝓝 gamma)) :
    Tendsto (fun n=>logScale n (S n)/L n) atTop (𝓝 (max (1/2) (gamma/4))) := by
  have H' := (critical_logS hg hSL hHL).max (hHL.div_const 4)
  apply H'.congr'
  filter_upwards [L_tendsto.eventually_gt_atTop 0] with n hn
  have E : H S n/L n/4=(H S n/4)/L n := by ring
  rw [E]
  exact max_div_div_right hn.le _ _

theorem logScale_supercritical {S:ℕ→ℝ}
    (hSL:Tendsto (fun n=>S n/L n) atTop atTop)
    (hSX:Tendsto (fun n=>S n/X n) atTop (𝓝 0))
    (hHL:Tendsto (fun n=>H S n/L n) atTop atTop) :
    Tendsto (fun n=>logScale n (S n)/H S n) atTop (𝓝 (1/4)) := by
  have hS := S_top_of_SL hSL
  have h2 : Tendsto (fun n=>H S n/H S n/4) atTop (𝓝 (1/4)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hS.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hs hx
    rw [div_self (show H S n≠0 by unfold H; positivity)]
  have H' := (supercritical_logS hSL hSX hHL).max h2
  norm_num at H'
  apply H'.congr'
  filter_upwards [hS.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hs hx
  have E : H S n/H S n/4=(H S n/4)/H S n := by ring
  rw [E]
  exact max_div_div_right (show 0≤H S n by unfold H; positivity) _ _

#print axioms subcritical_log_limit
#print axioms logScale_subcritical
#print axioms logScale_critical
#print axioms logScale_supercritical
end Erdos983Intermediate.Growth
