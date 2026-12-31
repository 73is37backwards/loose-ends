module
public import problems.erdos_0983.lean.growth.GrowthScalar
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real Asymptotics
open scoped Topology

noncomputable def sampleY (Y:ℝ) : ℕ := ⌊exp Y⌋₊
noncomputable def sampleK (n y:ℕ) : ℝ := (y:ℝ)/(100*L n)

/-- Flooring an exponential changes its logarithm by at most log 2, once large. -/
theorem sample_floor_log {Y : ℝ} (hY : log 4≤Y) :
    2≤sampleY Y ∧ Y-log 2≤log (sampleY Y:ℝ) ∧ log (sampleY Y:ℝ)≤Y := by
  have hE : (4:ℝ)≤exp Y := by rw [←Real.exp_log (by norm_num : (0:ℝ)<4)]; exact Real.exp_le_exp.mpr hY
  have hF := Nat.lt_floor_add_one (exp Y)
  change exp Y < (sampleY Y:ℝ)+1 at hF
  have hF' : (sampleY Y:ℝ)≤exp Y := Nat.floor_le (by positivity)
  have h2R : (2:ℝ)≤sampleY Y := by linarith
  have h2 : 2≤sampleY Y := by exact_mod_cast h2R
  have hhalf : exp Y/2≤(sampleY Y:ℝ) := by linarith
  have hlog := Real.log_le_log (by positivity : 0<exp Y/2) hhalf
  rw [Real.log_div (Real.exp_pos Y).ne' (by norm_num : (2:ℝ)≠0),Real.log_exp] at hlog
  exact ⟨h2,hlog,by simpa using Real.log_le_log (show 0<(sampleY Y:ℝ) by linarith) hF'⟩

/-- The extra sample-normalizing logarithm is negligible compared with the
squared-deficit scale, even in the critical transition. -/
theorem sample_log_normalizer {S : ℕ→ℝ} {c : ℝ} (hc : 0<c)
    (hH : Tendsto (H S) atTop atTop) (hLH : ∀ᶠ n in atTop,c*L n≤H S n) :
    Tendsto (fun n => log (100*L n)/H S n) atTop (𝓝 0) := by
  have hlo : Tendsto (fun n => log (L n)/L n) atTop (𝓝 0) := by
    have this := (Real.isLittleO_log_id_atTop.comp_tendsto L_tendsto).tendsto_div_nhds_zero
    exact this
  have hbase : Tendsto (fun n=>log (100*L n)/L n) atTop (𝓝 0) := by
    have hC := L_tendsto.inv_tendsto_atTop.const_mul (log 100)
    apply (show Tendsto (fun n => log 100*(L n)⁻¹ + log (L n)/L n) atTop (𝓝 0) by simpa using hC.add hlo).congr'
    filter_upwards [L_tendsto.eventually_gt_atTop 0] with n hn
    rw [Real.log_mul (by norm_num) hn.ne',add_div]; simp only [div_eq_mul_inv]
  have hup : Tendsto (fun n => (log (100*L n)/L n)/c) atTop (𝓝 0) := by simpa using hbase.div_const c
  apply squeeze_zero' ?_ ?_ hup
  · filter_upwards [L_tendsto.eventually_ge_atTop 1,hH.eventually_gt_atTop 0] with n hL hH
    exact div_nonneg (Real.log_nonneg (by linarith)) hH.le
  · filter_upwards [L_tendsto.eventually_ge_atTop 1,hH.eventually_gt_atTop 0,hLH] with n hL hH h
    rw [div_div]
    exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity) (by nlinarith only [h])

/-- Logarithmic scaling of the sample size, its Bernoulli weight, and the final radius. -/
theorem upper_sample_scales {S Y : ℕ→ℝ} {C c : ℝ} (hC:0<C) (hc:0<c)
    (hY:Tendsto Y atTop atTop) (hYH:Tendsto (fun n=>Y n/H S n) atTop (𝓝 C))
    (hH:Tendsto (H S) atTop atTop) (hS:Tendsto S atTop atTop)
    (hsmall:Tendsto (fun n=>S n/X n) atTop (𝓝 0))
    (hLH:∀ᶠ n in atTop,c*L n≤H S n) :
    let y := fun n => sampleY (Y n)
    let K := fun n => sampleK n (y n)
    (∀ᶠ n in atTop,2≤y n) ∧
    Tendsto (fun n=>log (y n:ℝ)/H S n) atTop (𝓝 C) ∧
    Tendsto (fun n=>log (K n)/H S n) atTop (𝓝 C) ∧
    Tendsto (fun n=>log (y n:ℝ)/S n) atTop (𝓝 0) ∧
    Tendsto (fun n=>log ((4*y n+4:ℕ):ℝ)/H S n) atTop (𝓝 C) ∧
    Tendsto K atTop atTop := by
  let y := fun n=>sampleY (Y n)
  let K := fun n=>sampleK n (y n)
  have hy : ∀ᶠ n in atTop,2≤y n ∧ Y n-log 2≤log (y n:ℝ) ∧ log (y n:ℝ)≤Y n := by
    filter_upwards [hY.eventually_ge_atTop (log 4)] with n hn
    exact sample_floor_log hn
  have h2 : ∀ᶠ n in atTop,2≤y n := hy.mono fun n hn=>hn.1
  have hyH : Tendsto (fun n=>log (y n:ℝ)/H S n) atTop (𝓝 C) := by
    have hD := hYH.sub (hH.inv_tendsto_atTop.const_mul (log 2))
    have hlo : Tendsto (fun n=>(Y n-log 2)/H S n) atTop (𝓝 C) := by
      apply (show Tendsto (fun n=>Y n/H S n-log 2*(H S n)⁻¹) atTop (𝓝 C) by simpa using hD).congr'
      exact Eventually.of_forall (fun n=>by ring)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hYH
    · filter_upwards [hy,hH.eventually_gt_atTop 0] with n hn hH
      exact div_le_div_of_nonneg_right hn.2.1 hH.le
    · filter_upwards [hy,hH.eventually_gt_atTop 0] with n hn hH
      exact div_le_div_of_nonneg_right hn.2.2 hH.le
  have hKH : Tendsto (fun n=>log (K n)/H S n) atTop (𝓝 C) := by
    have hD := hyH.sub (sample_log_normalizer hc hH hLH)
    apply (show Tendsto (fun n=>log (y n:ℝ)/H S n-log (100*L n)/H S n) atTop (𝓝 C) by simpa using hD).congr'
    filter_upwards [h2,L_tendsto.eventually_gt_atTop 0] with n hn hL
    have hy0 : 0<(y n:ℝ) := by exact_mod_cast (show 0<y n by omega)
    dsimp [K,sampleK]
    rw [Real.log_div hy0.ne' (show (100*L n:ℝ)≠0 by positivity),sub_div]
  have hyS : Tendsto (fun n=>log (y n:ℝ)/S n) atTop (𝓝 0) := by
    have H' := hyH.mul hsmall
    apply (show Tendsto (fun n=>log (y n:ℝ)/H S n*(S n/X n)) atTop (𝓝 0) by simpa using H').congr'
    filter_upwards [hS.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hn hx
    dsimp [H]
    field_simp
  have hrH : Tendsto (fun n=>log ((4*y n+4:ℕ):ℝ)/H S n) atTop (𝓝 C) := by
    have H' := hyH.add (hH.inv_tendsto_atTop.const_mul (log 8))
    have hup : Tendsto (fun n=>(log (y n:ℝ)+log 8)/H S n) atTop (𝓝 C) := by
      apply (show Tendsto (fun n=>log (y n:ℝ)/H S n+log 8*(H S n)⁻¹) atTop (𝓝 C) by simpa using H').congr'
      exact Eventually.of_forall (fun n=>by ring)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hyH hup
    · filter_upwards [h2,hH.eventually_gt_atTop 0] with n hn hH
      have hy0 : 0<(y n:ℝ) := by exact_mod_cast (show 0<y n by omega)
      apply div_le_div_of_nonneg_right _ hH.le
      apply Real.log_le_log hy0
      push_cast; linarith
    · filter_upwards [h2,hH.eventually_gt_atTop 0] with n hn hH
      have hy1 : (1:ℝ)≤y n := by exact_mod_cast (show 1≤y n by omega)
      have hy0 : 0<(y n:ℝ) := by linarith
      apply div_le_div_of_nonneg_right _ hH.le
      have ht : ((4*y n+4:ℕ):ℝ)≤(y n:ℝ)*8 := by push_cast; linarith
      have H := Real.log_le_log (show 0<((4*y n+4:ℕ):ℝ) by positivity) ht
      rw [Real.log_mul hy0.ne' (by norm_num)] at H
      exact H
  have hK : Tendsto K atTop atTop := by
    have hlogK : Tendsto (fun n=>log (K n)) atTop atTop := by
      apply (hKH.pos_mul_atTop hC hH).congr'
      filter_upwards [hH.eventually_gt_atTop 0] with n hn
      field_simp
    apply (Real.tendsto_exp_atTop.comp hlogK).congr'
    filter_upwards [h2,L_tendsto.eventually_gt_atTop 0] with n hn hL
    change exp (log (K n))=K n
    have hy0 : 0<(y n:ℝ) := by exact_mod_cast (show 0<y n by omega)
    exact Real.exp_log (by dsimp [K,sampleK]; positivity)
  exact ⟨h2,hyH,hKH,hyS,hrH,hK⟩

/-- Exponential sample size wins against the high-omega cutoff in both the
critical and supercritical regimes. -/
theorem upper_sample_omega_cap {S Y : ℕ→ℝ} {a C : ℝ} (ha : 1/2<a) (hC:0<C)
    (hY:Tendsto Y atTop atTop) (hYH:Tendsto (fun n=>Y n/H S n) atTop (𝓝 C))
    (hH:Tendsto (H S) atTop atTop) (hS:Tendsto S atTop atTop)
    (hSL:Tendsto (fun n=>S n/L n) atTop atTop) (hYL:∀ᶠ n in atTop,a*L n≤Y n) :
    ∀ᶠ n in atTop, 4*⌈2*Phase.R (S n) (L n)⌉₊≤sampleY (Y n)/2 ∧
      (sampleY (Y n):ℝ)≥32*S n := by
  let e := 1-1/(2*a)
  have he : 0<e := by
    dsimp [e]
    have hn : (0:ℝ)<2*a := by linarith
    apply sub_pos.mpr
    apply (div_lt_iff₀ hn).mpr
    linarith
  have hlogH : Tendsto (fun n=>log (H S n)/H S n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hH).tendsto_div_nhds_zero
  have hgap : Tendsto (fun n=>Y n-log (S n)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hY.const_mul_atTop (show 0<e/2 by positivity))
    filter_upwards [hlogH.eventually_lt_const (show 0<e*C/2 by positivity),
      hYH.eventually_const_lt (show C/2<C by linarith),hH.eventually_gt_atTop 0,
      hS.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0,hYL] with n hh hy hH hs hx hyl
    have H1 := (div_lt_iff₀ hH).mp hh
    have H2 := (lt_div_iff₀ hH).mp hy
    have H3 := mul_lt_mul_of_pos_left H2 he
    have H4 : log (H S n)≤e*Y n := by nlinarith only [H1,H3]
    have H5 : log (H S n)=2*log (S n)-L n := by
      dsimp [H,L]
      rw [Real.log_div (by positivity : S n^2≠0) hx.ne',Real.log_pow]
      norm_num
    have ha0 : (0:ℝ)<a := by linarith
    have H6 : L n≤Y n/a := (le_div_iff₀ ha0).mpr (by nlinarith only [hyl])
    have H7 : Y n/a=2*(1-e)*Y n := by dsimp [e]; field_simp; ring
    rw [H7] at H6
    nlinarith only [H4,H5,H6]
  have hexp : ∀ᶠ n in atTop,64*S n≤exp (Y n) := by
    filter_upwards [hgap.eventually_ge_atTop (log 64),hS.eventually_gt_atTop 0] with n hn hs
    have hh := Real.exp_le_exp.mpr hn
    rw [Real.exp_log (by norm_num : (0:ℝ)<64),Real.exp_sub,Real.exp_log hs] at hh
    exact (le_div_iff₀ hs).mp hh
  filter_upwards [hexp,Phase.floor_exp_lower Y hY,hS.eventually_ge_atTop 1,
    L_tendsto.eventually_gt_atTop 0,hSL.eventually_ge_atTop (exp 1)] with n heY hf hs hL hSL
  have hy : 32*S n≤(sampleY (Y n):ℝ) := by change exp (Y n)/2≤(sampleY (Y n):ℝ) at hf; linarith
  have hlog : 1≤log (S n/L n) := by
    have HH := Real.log_le_log (Real.exp_pos 1) hSL
    simpa using HH
  let u := ⌈2*Phase.R (S n) (L n)⌉₊
  have hu : (u:ℝ)≤3*S n := by
    have H1 : Phase.R (S n) (L n)≤S n := by
      unfold Phase.R
      exact div_le_self (by linarith) hlog
    have H2 := Nat.ceil_lt_add_one (show 0≤2*Phase.R (S n) (L n) by unfold Phase.R; positivity)
    change (u:ℝ)<2*Phase.R (S n) (L n)+1 at H2
    linarith
  have HR : (8*u:ℕ)≤sampleY (Y n) := by
    have HR' : 8*(u:ℝ)≤sampleY (Y n) := by linarith
    exact_mod_cast HR'
  exact ⟨by omega,hy⟩

#print axioms upper_sample_scales
#print axioms upper_sample_omega_cap
end Erdos983Intermediate.Growth
