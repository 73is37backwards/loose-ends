module
public import problems.erdos_0983.lean.growth.SharpLimits
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

/-- Above the critical window, the logarithm of the extremal function has
exact leading coefficient 1/4 on the squared logarithmic deficit scale. -/
theorem sharp_supercritical_bounds_of_engine (hengine:SharpUpperEngine) (hmert : Param.PublishedTwoSidedMertens)
    (k : ℕ→ℕ)
    (hk : ∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hsmall : Tendsto (fun n=>Phase.S k n/X n) atTop (𝓝 0))
    (hHL : Tendsto (fun n=>H (Phase.S k) n/L n) atTop atTop) :
    (∀ a:ℝ, a<1/4 → ∀ᶠ n in atTop,a<log (f (k n) n:ℝ)/H (Phase.S k) n) ∧
    (∀ b:ℝ, 1/4<b → ∀ᶠ n in atTop,log (f (k n) n:ℝ)/H (Phase.S k) n<b) := by
  have hLH : ∀ᶠ n in atTop,(2:ℝ)*L n≤H (Phase.S k) n := by
    filter_upwards [hHL.eventually_ge_atTop 2,L_tendsto.eventually_gt_atTop 0] with n hn hL
    exact (le_div_iff₀ hL).mp hn
  obtain ⟨hS,hSL⟩ := sharp_source_shape_from_critical (by norm_num : (0:ℝ)<2) hk hLH
  have hg : ∀ᶠ n in atTop, (2:ℝ)*X n*L n≤(Phase.S k n)^2 := by
    filter_upwards [hLH,X_tendsto.eventually_gt_atTop 0] with n h hn
    have H' := (le_div_iff₀ hn).mp h
    linarith only [show 2*X n*L n=2*L n*X n by ring,H']
  have hk' := hk.mono (fun _ h=>h.1)
  constructor
  · intro a ha
    let a' := (max a 0+1/4)/2
    have ha'0 : 0<a' := by dsimp [a']; linarith [le_max_right a 0]
    have ha' : a'<1/4 := by dsimp [a']; linarith [max_lt ha (by norm_num: (0:ℝ)<1/4)]
    have haa' : a<a' := by dsimp [a']; linarith [le_max_left a 0, max_lt ha (by norm_num: (0:ℝ)<1/4)]
    exact (hypergraph_log_lower ha'0 ha' (by norm_num : (1:ℝ)<2) hS hsmall hSL hg hk'
      (sharp_source_excess_exact k hk')).mono (fun _ h=>haa'.trans h)
  · intro b hb
    exact sharp_source_supercritical_upper hengine k hb hk' hS hSL hsmall hHL hmert

/-- In the critical window, the logarithmic exponent is exactly max(1/2,gamma/4). -/
theorem sharp_critical_bounds_of_engine (hengine:SharpUpperEngine) (hmert : Param.PublishedTwoSidedMertens)
    (k : ℕ→ℕ) {gamma:ℝ} (hg : 0<gamma)
    (hk : ∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hsmall : Tendsto (fun n=>Phase.S k n/X n) atTop (𝓝 0))
    (hHL : Tendsto (fun n=>H (Phase.S k) n/L n) atTop (𝓝 gamma)) :
    (∀ a:ℝ, a<max (1/2) (gamma/4) →
       ∀ᶠ n in atTop,a<log (f (k n) n:ℝ)/L n) ∧
    (∀ b:ℝ, max (1/2) (gamma/4)<b →
       ∀ᶠ n in atTop,log (f (k n) n:ℝ)/L n<b) := by
  have hLH : ∀ᶠ n in atTop,(gamma/2)*L n≤H (Phase.S k) n := by
    filter_upwards [hHL.eventually_const_lt (show gamma/2<gamma by linarith),
      L_tendsto.eventually_gt_atTop 0] with n hn hL
    exact ((lt_div_iff₀ hL).mp hn).le
  obtain ⟨hS,hSL⟩ := sharp_source_shape_from_critical (by positivity : 0<gamma/2) hk hLH
  have hk' := hk.mono (fun _ h=>h.1)
  have hlo : ∀ᶠ n in atTop,(gamma/2)*X n*L n≤(Phase.S k n)^2 := by
    filter_upwards [hLH,X_tendsto.eventually_gt_atTop 0] with n h hn
    have H' := (le_div_iff₀ hn).mp h
    linarith only [H',show gamma/2*X n*L n=gamma/2*L n*X n by ring]
  have hhi : ∀ᶠ n in atTop,(Phase.S k n)^2≤(gamma+1)*X n*L n := by
    filter_upwards [hHL.eventually_lt_const (show gamma<gamma+1 by linarith),
      L_tendsto.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n h hl hx
    have H' := (div_lt_iff₀ hl).mp h
    have H'' := (div_lt_iff₀ hx).mp H'
    exact le_of_lt (by linarith only [H'',show (gamma+1)*L n*X n=(gamma+1)*X n*L n by ring])
  have hcap := critical_S_cap (show 0<gamma+1 by linarith) hS hhi
  constructor
  · intro a ha
    by_cases hbase : a<1/2
    · exact critical_harmonic_log_lower hbase (by positivity : 0<gamma/2) hSL hcap hlo hk'
        (Phase.excess_exp_eq_eventual k hk') hmert
    · have hga : a<gamma/4 := by
        rcases lt_max_iff.mp ha with h|h
        · exact (hbase h).elim
        · exact h
      have hg2 : 2<gamma := by linarith
      let g := (1+gamma)/2
      have hg1 : 1<g := by dsimp [g]; linarith
      have hgg : g<gamma := by dsimp [g]; linarith
      let c := (a/gamma+1/4)/2
      have ha0 : 0<a := by linarith
      have hc0 : 0<c := by dsimp [c]; positivity
      have hc1 : c<1/4 := by
        have J := (div_lt_iff₀ hg).mpr (show a<(1/4:ℝ)*gamma by linarith)
        dsimp [c]; linarith
      have hca : a<c*gamma := by
        apply (div_lt_iff₀ hg).mp
        have J := (div_lt_iff₀ hg).mpr (show a<(1/4:ℝ)*gamma by linarith)
        dsimp [c]; linarith
      have hgam : ∀ᶠ n in atTop,g*X n*L n≤(Phase.S k n)^2 := by
        filter_upwards [hHL.eventually_const_lt hgg,L_tendsto.eventually_gt_atTop 0,
          X_tendsto.eventually_gt_atTop 0] with n h hl hx
        have H' := (lt_div_iff₀ hl).mp h
        have H'' := (lt_div_iff₀ hx).mp H'
        exact le_of_lt (by linarith only [H'',show g*L n*X n=g*X n*L n by ring])
      have hlow := hypergraph_log_lower hc0 hc1 hg1 hS hsmall hSL hgam hk'
        (sharp_source_excess_exact k hk')
      have hratio : a/c<gamma := (div_lt_iff₀ hc0).mpr (by simpa [mul_comm] using hca)
      filter_upwards [hlow,hHL.eventually_const_lt hratio,L_tendsto.eventually_gt_atTop 0,
        hS.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hl hr hL hSn hX
      have hH : 0<H (Phase.S k) n := by unfold H; positivity
      have hr' : a<c*(H (Phase.S k) n/L n) := by
        have J := (div_lt_iff₀ hc0).mp hr
        simpa [mul_comm] using J
      have hmul := mul_lt_mul_of_pos_right hl (div_pos hH hL)
      have heq : log (f (k n) n:ℝ)/H (Phase.S k) n * (H (Phase.S k) n/L n) =
          log (f (k n) n:ℝ)/L n := by field_simp
      rw [heq] at hmul
      exact hr'.trans hmul
  · intro b hb
    exact sharp_source_critical_upper hengine k hg hb hk' hS hSL hsmall hHL hmert

/-- Exact supercritical limit, with the verified upper engine supplied. -/
theorem sharp_supercritical_limit_of_engine (hengine:SharpUpperEngine)
    (hmert : Param.PublishedTwoSidedMertens) (k : ℕ→ℕ)
    (hk : ∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hsmall : Tendsto (fun n=>Phase.S k n/X n) atTop (𝓝 0))
    (hHL : Tendsto (fun n=>H (Phase.S k) n/L n) atTop atTop) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/H (Phase.S k) n) atTop (𝓝 (1/4:ℝ)) := by
  obtain ⟨hlo,hhi⟩ := sharp_supercritical_bounds_of_engine hengine hmert k hk hsmall hHL
  exact tendsto_order.mpr ⟨hlo,hhi⟩

/-- Exact critical limit for every positive gamma, with the verified engine supplied. -/
theorem sharp_critical_limit_of_engine (hengine:SharpUpperEngine)
    (hmert : Param.PublishedTwoSidedMertens) (k : ℕ→ℕ) {gamma:ℝ} (hg : 0<gamma)
    (hk : ∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hsmall : Tendsto (fun n=>Phase.S k n/X n) atTop (𝓝 0))
    (hHL : Tendsto (fun n=>H (Phase.S k) n/L n) atTop (𝓝 gamma)) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/L n) atTop (𝓝 (max (1/2) (gamma/4))) := by
  obtain ⟨hlo,hhi⟩ := sharp_critical_bounds_of_engine hengine hmert k hg hk hsmall hHL
  exact tendsto_order.mpr ⟨hlo,hhi⟩

#print axioms sharp_supercritical_limit_of_engine
#print axioms sharp_critical_limit_of_engine
end Erdos983Intermediate.Growth
