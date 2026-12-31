module
public import problems.erdos_0983.lean.growth.AsymptoticLowerNormalized
public import problems.erdos_0983.lean.growth.HarmonicCritical
public import problems.erdos_0983.lean.growth.SampleScales
public import problems.erdos_0983.lean.phase.Main
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

/-- The proved sharp finite-graph upper construction, exposed as a
compositional interface for the final normalized limits. -/
def SharpUpperEngine : Prop :=
  ∀ {S Y : ℕ→ℝ} {t : ℕ→ℕ} {a C c : ℝ},
    1/2<a → 1/4<C → 0<c →
    Tendsto S atTop atTop → Tendsto (H S) atTop atTop →
    Tendsto (fun n=>S n/L n) atTop atTop →
    Tendsto (fun n=>S n/X n) atTop (𝓝 0) →
    Tendsto Y atTop atTop → Tendsto (fun n=>Y n/H S n) atTop (𝓝 C) →
    (∀ᶠ n in atTop,c*L n≤H S n) → (∀ᶠ n in atTop,a*L n≤Y n) →
    (∀ᶠ n in atTop,(t n:ℝ)=exp (X n-S n)) → Param.PublishedTwoSidedMertens →
    ∃ R0:ℕ,0<R0 ∧ ∀ᶠ n in atTop,f (n.primeCounting+t n) n≤R0*sampleY (Y n)

/-- A fixed graph-gadget multiplier does not alter the logarithmic scale. -/
theorem sample_mul_log_normalized {S Y : ℕ→ℝ} {C : ℝ} {R0 : ℕ}
    (hR0:0<R0) (hH:Tendsto (H S) atTop atTop)
    (hy:∀ᶠ n in atTop,2≤sampleY (Y n))
    (hyH:Tendsto (fun n=>log (sampleY (Y n):ℝ)/H S n) atTop (𝓝 C)) :
    Tendsto (fun n=>log ((R0*sampleY (Y n):ℕ):ℝ)/H S n) atTop (𝓝 C) := by
  have hC := hH.inv_tendsto_atTop.const_mul (log (R0:ℝ))
  have T := hC.add hyH
  simp only [mul_zero,zero_add] at T
  apply T.congr'
  filter_upwards [hy] with n hn
  have hy0 : 0<(sampleY (Y n):ℝ) := by exact_mod_cast (show 0<sampleY (Y n) by omega)
  rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast hR0.ne') hy0.ne',add_div]
  simp only [Pi.inv_apply,div_eq_mul_inv]

/-- Sharp supercritical upper exponent. -/
theorem sharp_supercritical_log_upper (hengine:SharpUpperEngine)
    {S : ℕ→ℝ} {t : ℕ→ℕ} {b : ℝ} (hb:1/4<b)
    (hS : Tendsto S atTop atTop)
    (hSL : Tendsto (fun n=>S n/L n) atTop atTop)
    (hsmall : Tendsto (fun n=>S n/X n) atTop (𝓝 0))
    (hHL : Tendsto (fun n=>H S n/L n) atTop atTop)
    (ht : ∀ᶠ n in atTop,(t n:ℝ)=exp (X n-S n))
    (hmert : Param.PublishedTwoSidedMertens) :
    ∀ᶠ n in atTop, log (f (n.primeCounting+t n) n:ℝ)/H S n<b := by
  let C := (b+1/4)/2
  have hC : 1/4<C := by dsimp [C]; linarith
  have hCb : C<b := by dsimp [C]; linarith
  let Y := fun n=>C*H S n
  have hLH : ∀ᶠ n in atTop, 1*L n≤H S n := by
    filter_upwards [hHL.eventually_ge_atTop 1,L_tendsto.eventually_gt_atTop 0] with n hn hL
    exact (le_div_iff₀ hL).mp hn
  have hH : Tendsto (H S) atTop atTop := by
    refine tendsto_atTop_mono' atTop hLH ?_
    exact L_tendsto.const_mul_atTop (by norm_num)
  have hY : Tendsto Y atTop atTop := hH.const_mul_atTop (by linarith)
  have hYH : Tendsto (fun n=>Y n/H S n) atTop (𝓝 C) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hH.eventually_gt_atTop 0] with n hn
    dsimp [Y]; field_simp [hn.ne']
  have hYL : ∀ᶠ n in atTop, 1*L n≤Y n := by
    filter_upwards [hHL.eventually_ge_atTop (1/C),L_tendsto.eventually_gt_atTop 0] with n hn hL
    have H1 := (le_div_iff₀ hL).mp hn
    have H2 : 0<C := by linarith
    have H3 := mul_le_mul_of_nonneg_left H1 H2.le
    dsimp [Y]
    have E : C*(1/C*L n)=L n := by field_simp [H2.ne']
    rw [E] at H3
    simpa using H3
  obtain ⟨R0,hR0,hub⟩ := hengine (a:=1) (c:=1) (by norm_num) hC (by norm_num)
    hS hH hSL hsmall hY hYH hLH hYL ht hmert
  have hscale := upper_sample_scales (show 0<C by linarith) (by norm_num : (0:ℝ)<1) hY hYH hH hS hsmall hLH
  have hrscale := sample_mul_log_normalized hR0 hH hscale.1 hscale.2.1
  filter_upwards [hub,hrscale.eventually_lt_const hCb,hH.eventually_gt_atTop 0] with n hu hs hp
  by_cases hf : f (n.primeCounting+t n) n=0
  · simp [hf]; linarith
  · have hf0 : 0<(f (n.primeCounting+t n) n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hf
    exact (div_le_div_of_nonneg_right (Real.log_le_log hf0 (by exact_mod_cast hu)) hp.le).trans_lt hs

/-- Sharp critical upper exponent, max(1/2,gamma/4). -/
theorem sharp_critical_log_upper (hengine:SharpUpperEngine)
    {S : ℕ→ℝ} {t : ℕ→ℕ} {gamma b : ℝ}
    (hg : 0<gamma) (hb:max (1/2) (gamma/4)<b)
    (hS : Tendsto S atTop atTop)
    (hSL : Tendsto (fun n=>S n/L n) atTop atTop)
    (hsmall : Tendsto (fun n=>S n/X n) atTop (𝓝 0))
    (hHL : Tendsto (fun n=>H S n/L n) atTop (𝓝 gamma))
    (ht : ∀ᶠ n in atTop,(t n:ℝ)=exp (X n-S n))
    (hmert : Param.PublishedTwoSidedMertens) :
    ∀ᶠ n in atTop, log (f (n.primeCounting+t n) n:ℝ)/L n<b := by
  let a := (b+max (1/2) (gamma/4))/2
  let C := a/gamma
  have ha : 1/2<a := by dsimp [a]; linarith [le_max_left (1/2:ℝ) (gamma/4)]
  have hab : a<b := by dsimp [a]; linarith only [hb]
  have hC : 1/4<C := by
    dsimp [C]
    apply (lt_div_iff₀ hg).mpr
    dsimp [a]; linarith [le_max_right (1/2:ℝ) (gamma/4)]
  let Y := fun n=>a*L n
  have hLH : ∀ᶠ n in atTop,(gamma/2)*L n≤H S n := by
    filter_upwards [hHL.eventually_const_lt (show gamma/2<gamma by linarith),L_tendsto.eventually_gt_atTop 0] with n hn hL
    exact ((lt_div_iff₀ hL).mp hn).le
  have hH : Tendsto (H S) atTop atTop := by
    refine tendsto_atTop_mono' atTop hLH ?_
    exact L_tendsto.const_mul_atTop (by positivity)
  have hY : Tendsto Y atTop atTop := L_tendsto.const_mul_atTop (by linarith)
  have hYH : Tendsto (fun n=>Y n/H S n) atTop (𝓝 C) := by
    have H' := (tendsto_const_nhds (x:=a) (f:=atTop)).div hHL hg.ne'
    apply H'.congr'
    filter_upwards [L_tendsto.eventually_gt_atTop 0,hH.eventually_gt_atTop 0] with n hn hh
    dsimp [Y]
    field_simp [hn.ne',hh.ne']
  have hYL : ∀ᶠ n in atTop,a*L n≤Y n := Eventually.of_forall (fun n=>le_rfl)
  obtain ⟨R0,hR0,hub⟩ := hengine ha hC (show 0<gamma/2 by positivity)
    hS hH hSL hsmall hY hYH hLH hYL ht hmert
  have hscale := upper_sample_scales (show 0<C by linarith) (show 0<gamma/2 by positivity) hY hYH hH hS hsmall hLH
  have hrscale := sample_mul_log_normalized hR0 hH hscale.1 hscale.2.1
  have hscaleL : Tendsto (fun n=>log ((R0*sampleY (Y n):ℕ):ℝ)/L n) atTop (𝓝 a) := by
    have H' := hrscale.mul hHL
    have E : C*gamma=a := by dsimp [C]; field_simp
    rw [E] at H'
    apply H'.congr'
    filter_upwards [hH.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  filter_upwards [hub,hscaleL.eventually_lt_const hab,L_tendsto.eventually_gt_atTop 0] with n hu hs hp
  by_cases hf : f (n.primeCounting+t n) n=0
  · simp [hf]; linarith
  · have hf0 : 0<(f (n.primeCounting+t n) n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hf
    exact (div_le_div_of_nonneg_right (Real.log_le_log hf0 (by exact_mod_cast hu)) hp.le).trans_lt hs

theorem sharp_source_excess_exact (k : ℕ→ℕ) (hk : ∀ᶠ n in atTop,n.primeCounting<k n) :
    ∀ᶠ n in atTop, (excess n (k n):ℝ)=exp (X n-Phase.S k n) := by
  filter_upwards [Phase.excess_exp_eq_eventual k hk,eventually_gt_atTop (0:ℕ)] with n he hn
  rw [he,show X n-Phase.S k n=log (n:ℝ)+(-Phase.S k n) by rfl,Real.exp_add,Real.exp_log (by exact_mod_cast hn)]

/-- Source nonnegativity and a positive critical-scale lower bound imply all
high-deficit growth hypotheses needed by the upper and lower proofs. -/
theorem sharp_source_shape_from_critical {k : ℕ→ℕ} {c : ℝ} (hc : 0<c)
    (hk : ∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hLH : ∀ᶠ n in atTop,c*L n≤H (Phase.S k) n) :
    Tendsto (Phase.S k) atTop atTop ∧
    Tendsto (fun n=>Phase.S k n/L n) atTop atTop := by
  have hLX : Tendsto (fun n=>L n/X n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto X_tendsto).tendsto_div_nhds_zero
  have hS0 : ∀ᶠ n in atTop, 0≤Phase.S k n := by
    filter_upwards [hk,eventually_gt_atTop (0:ℕ)] with n hn hn0
    have ht : 0<excess n (k n) := excess_pos hn.1
    have htn : excess n (k n)≤n := by unfold excess; omega
    unfold Phase.S
    exact Real.log_nonneg ((le_div_iff₀ (by exact_mod_cast ht : (0:ℝ)<excess n (k n))).mpr (by simpa only [one_mul] using (show (excess n (k n):ℝ)≤n by exact_mod_cast htn)))
  have hSL : Tendsto (fun n=>Phase.S k n/L n) atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro A
    let B := max A 1
    have hB : 0<B := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    filter_upwards [hS0,hLH,L_tendsto.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0,
      hLX.eventually_lt_const (show 0<c/B^2 by positivity)] with n hs hH hL hX hratio
    have H3 := (lt_div_iff₀ (show 0<B^2 by positivity)).mp (show L n/X n < c/B^2 from hratio)
    have H4 := mul_lt_mul_of_pos_right H3 hX
    have H5 : B^2*L n<c*X n := by field_simp [hX.ne'] at H4; nlinarith only [H4]
    have H6 : c*L n*X n≤(Phase.S k n)^2 := (le_div_iff₀ hX).mp hH
    have H7 := mul_lt_mul_of_pos_right H5 hL
    have H8 : (B*L n)^2≤(Phase.S k n)^2 := by nlinarith only [H6,H7]
    have H9 : B*L n≤Phase.S k n := by nlinarith only [H8,hs,mul_pos hB hL]
    exact (le_max_left A 1).trans ((le_div_iff₀ hL).mpr H9)
  refine ⟨?_,hSL⟩
  refine tendsto_atTop_mono' atTop ?_ L_tendsto
  filter_upwards [hSL.eventually_ge_atTop 1,L_tendsto.eventually_gt_atTop 0] with n hn hL
  have H := (le_div_iff₀ hL).mp hn
  simpa using H

/-- Source-parameter sharp supercritical upper, after supplying the verified engine. -/
theorem sharp_source_supercritical_upper (hengine:SharpUpperEngine) (k : ℕ→ℕ) {b : ℝ} (hb:1/4<b)
    (hk : ∀ᶠ n in atTop,n.primeCounting<k n)
    (hS : Tendsto (Phase.S k) atTop atTop)
    (hSL : Tendsto (fun n=>Phase.S k n/L n) atTop atTop)
    (hsmall : Tendsto (fun n=>Phase.S k n/X n) atTop (𝓝 0))
    (hHL : Tendsto (fun n=>H (Phase.S k) n/L n) atTop atTop)
    (hmert : Param.PublishedTwoSidedMertens) :
    ∀ᶠ n in atTop,log (f (k n) n:ℝ)/H (Phase.S k) n<b := by
  have hu := sharp_supercritical_log_upper hengine hb hS hSL hsmall hHL (sharp_source_excess_exact k hk) hmert
  filter_upwards [hu,hk] with n hn hk
  have he : n.primeCounting+excess n (k n)=k n := by unfold excess; omega
  simpa [he] using hn

/-- Source-parameter sharp critical upper, after supplying the verified engine. -/
theorem sharp_source_critical_upper (hengine:SharpUpperEngine) (k : ℕ→ℕ) {gamma b : ℝ} (hg : 0<gamma)
    (hb:max (1/2) (gamma/4)<b)
    (hk : ∀ᶠ n in atTop,n.primeCounting<k n)
    (hS : Tendsto (Phase.S k) atTop atTop)
    (hSL : Tendsto (fun n=>Phase.S k n/L n) atTop atTop)
    (hsmall : Tendsto (fun n=>Phase.S k n/X n) atTop (𝓝 0))
    (hHL : Tendsto (fun n=>H (Phase.S k) n/L n) atTop (𝓝 gamma))
    (hmert : Param.PublishedTwoSidedMertens) :
    ∀ᶠ n in atTop,log (f (k n) n:ℝ)/L n<b := by
  have hu := sharp_critical_log_upper hengine hg hb hS hSL hsmall hHL (sharp_source_excess_exact k hk) hmert
  filter_upwards [hu,hk] with n hn hk
  have he : n.primeCounting+excess n (k n)=k n := by unfold excess; omega
  simpa [he] using hn

#print axioms sharp_source_shape_from_critical
#print axioms sharp_source_supercritical_upper
#print axioms sharp_source_critical_upper
end Erdos983Intermediate.Growth
