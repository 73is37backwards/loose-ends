module
public import problems.erdos_0983.lean.growth.PolyPartition
public import problems.erdos_0983.lean.growth.SampleScales
public import problems.erdos_0983.lean.growth.AsymptoticUpper
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

noncomputable def polyY (β:ℝ) (n:ℕ) : ℕ := sampleY (β*X n)
noncomputable def polyB (b:ℝ) (n:ℕ) : ℕ := sampleY (b*X n)
noncomputable def polyM (t:ℕ→ℕ) (n:ℕ) : ℕ := sampleY (log (t n:ℝ)-10*L n)
noncomputable def polyR (β:ℝ) (l n:ℕ) : ℕ := 8*(4*l+2)*polyY β n
noncomputable def polyGraphD (η:ℝ) (n:ℕ) : ℕ := sampleY (η*X n)

/-- The logarithmic exponent of a product is the sum of those of the factors. -/
theorem poly_log_mul {f g:ℕ→ℝ} {a b:ℝ}
    (hf:∀ᶠ n in atTop,0<f n) (hg:∀ᶠ n in atTop,0<g n)
    (hfa:Tendsto (fun n=>log (f n)/X n) atTop (𝓝 a))
    (hgb:Tendsto (fun n=>log (g n)/X n) atTop (𝓝 b)) :
    Tendsto (fun n=>log (f n*g n)/X n) atTop (𝓝 (a+b)) := by
  apply (hfa.add hgb).congr'
  filter_upwards [hf,hg] with n hp hq
  rw [Real.log_mul hp.ne' hq.ne',add_div]

theorem poly_log_const (c:ℝ) : Tendsto (fun n:ℕ=>log c/X n) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using X_tendsto.inv_tendsto_atTop.const_mul (log c)

theorem poly_log_add_one {f:ℕ→ℝ} {a:ℝ} (hf:∀ᶠ n in atTop,1≤f n)
    (hfa:Tendsto (fun n=>log (f n)/X n) atTop (𝓝 a)) :
    Tendsto (fun n=>log (f n+1)/X n) atTop (𝓝 a) := by
  have hup : Tendsto (fun n=>log (2*f n)/X n) atTop (𝓝 a) := by
    simpa using poly_log_mul (f:=fun _=>2) (g:=f) (Eventually.of_forall (fun _=>by norm_num)) (hf.mono (fun _ h=>zero_lt_one.trans_le h)) (poly_log_const 2) hfa
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hfa hup
  · filter_upwards [hf,X_tendsto.eventually_gt_atTop 0] with n hn hx
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) hx.le
  · filter_upwards [hf,X_tendsto.eventually_gt_atTop 0] with n hn hx
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) hx.le

theorem poly_log_pow {f:ℕ→ℝ} {a:ℝ} (d:ℕ)
    (hfa:Tendsto (fun n=>log (f n)/X n) atTop (𝓝 a)) :
    Tendsto (fun n=>log ((f n)^d)/X n) atTop (𝓝 ((d:ℝ)*a)) := by
  apply (hfa.const_mul (d:ℝ)).congr
  intro n
  rw [Real.log_pow,mul_div_assoc]

theorem poly_log_lt {f g:ℕ→ℝ} {a b:ℝ} (hab:a<b)
    (hf:∀ᶠ n in atTop,0<f n) (hg:∀ᶠ n in atTop,0<g n)
    (hfa:Tendsto (fun n=>log (f n)/X n) atTop (𝓝 a))
    (hgb:Tendsto (fun n=>log (g n)/X n) atTop (𝓝 b)) :
    ∀ᶠ n in atTop,f n<g n := by
  filter_upwards [hf,hg,X_tendsto.eventually_gt_atTop 0,hfa.eventually_lt_const (show a<(a+b)/2 by linarith),hgb.eventually_const_lt (show (a+b)/2<b by linarith)] with n hp hq hx h1 h2
  apply (Real.log_lt_log_iff hp hq).mp
  exact (div_lt_div_iff_of_pos_right hx).mp (h1.trans h2)

theorem poly_floor_scale {Y:ℕ→ℝ} {a:ℝ} (ha:0<a)
    (hYX:Tendsto (fun n=>Y n/X n) atTop (𝓝 a)) :
    (∀ᶠ n in atTop,2≤sampleY (Y n)) ∧
    Tendsto (fun n=>log (sampleY (Y n):ℝ)/X n) atTop (𝓝 a) := by
  have hY : Tendsto Y atTop atTop := by
    apply (hYX.pos_mul_atTop ha X_tendsto).congr'
    filter_upwards [X_tendsto.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  have hf : ∀ᶠ n in atTop,2≤sampleY (Y n) ∧ Y n-log 2≤log (sampleY (Y n):ℝ) ∧ log (sampleY (Y n):ℝ)≤Y n := by
    filter_upwards [hY.eventually_ge_atTop (log 4)] with n hn
    exact sample_floor_log hn
  refine ⟨hf.mono fun _ h=>h.1,?_⟩
  have hlo : Tendsto (fun n=>(Y n-log 2)/X n) atTop (𝓝 a) := by
    apply (show Tendsto (fun n=>Y n/X n-log 2/X n) atTop (𝓝 a) by simpa using hYX.sub (poly_log_const 2)).congr
    intro n; rw [sub_div]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hYX
  · filter_upwards [hf,X_tendsto.eventually_gt_atTop 0] with n h hn
    exact div_le_div_of_nonneg_right h.2.1 hn.le
  · filter_upwards [hf,X_tendsto.eventually_gt_atTop 0] with n h hn
    exact div_le_div_of_nonneg_right h.2.2 hn.le

theorem poly_power_floor_scale {a:ℝ} (ha:0<a) :
    (∀ᶠ n in atTop,2≤sampleY (a*X n)) ∧
    Tendsto (fun n=>log (sampleY (a*X n):ℝ)/X n) atTop (𝓝 a) := by
  apply poly_floor_scale ha
  apply tendsto_const_nhds.congr'
  filter_upwards [X_tendsto.eventually_gt_atTop 0] with n hn
  field_simp [hn.ne']

theorem poly_m_scale {t:ℕ→ℕ} {α:ℝ} (ha:0<α)
    (ht:Tendsto (fun n=>log (t n:ℝ)/X n) atTop (𝓝 α)) :
    (∀ᶠ n in atTop,2≤polyM t n) ∧
    Tendsto (fun n=>log (polyM t n:ℝ)/X n) atTop (𝓝 α) := by
  unfold polyM
  apply poly_floor_scale ha
  apply (show Tendsto (fun n=>log (t n:ℝ)/X n-10*(L n/X n)) atTop (𝓝 α) by simpa using ht.sub ((show Tendsto (fun n=>L n/X n) atTop (𝓝 0) from (Real.isLittleO_log_id_atTop.comp_tendsto X_tendsto).tendsto_div_nhds_zero).const_mul 10)).congr
  intro n; ring

theorem poly_log_index : Tendsto (fun n=>log ((Nat.log 2 n+2:ℕ):ℝ)/X n) atTop (𝓝 0) := by
  have hLX : Tendsto (fun n=>L n/X n) atTop (𝓝 0) := (Real.isLittleO_log_id_atTop.comp_tendsto X_tendsto).tendsto_div_nhds_zero
  have hi : Tendsto (fun n=>log ((Nat.log 2 n+1:ℕ):ℝ)/X n) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ (show Tendsto (fun n=>2*(L n/X n)) atTop (𝓝 0) by simpa using hLX.const_mul 2)
    · filter_upwards [X_tendsto.eventually_gt_atTop 0] with n hx
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤Nat.log 2 n+1 by omega))) hx.le
    · filter_upwards [X_tendsto.eventually_gt_atTop 0,upper_J_bound] with n hx hn
      have H := Real.log_le_log (show 0<((Nat.log 2 n+1:ℕ):ℝ) by positivity) hn
      rw [Real.log_exp] at H
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right H hx.le
  apply (poly_log_add_one (Eventually.of_forall (fun n=>by exact_mod_cast (show 1≤Nat.log 2 n+1 by omega))) hi).congr
  intro n; push_cast; congr 1; congr 1; ring

theorem poly_prime_scale : Tendsto (fun n=>log (n.primeCounting:ℝ)/X n) atTop (𝓝 1) := by
  have hLX : Tendsto (fun n=>L n/X n) atTop (𝓝 0) := (Real.isLittleO_log_id_atTop.comp_tendsto X_tendsto).tendsto_div_nhds_zero
  have hbound (c:ℝ) : Tendsto (fun n=>(X n+log c-L n)/X n) atTop (𝓝 1) := by
    have H := ((tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).add (poly_log_const c)).sub hLX
    simp only [add_zero,sub_zero] at H
    apply H.congr'
    filter_upwards [X_tendsto.eventually_gt_atTop 0] with n hx
    field_simp [hx.ne']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hbound (9/10)) (hbound (11/10))
  · filter_upwards [Param.pnt_tenth_bounds,X_tendsto.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n hn hx hn0
    change (9/10:ℝ)*n≤(n.primeCounting:ℝ)*X n ∧ (n.primeCounting:ℝ)*X n≤(11/10:ℝ)*n at hn
    have hπ : 0<(n.primeCounting:ℝ) := by
      by_contra! h
      have H := mul_nonpos_of_nonpos_of_nonneg h hx.le
      have hnR : 0<(n:ℝ) := by exact_mod_cast hn0
      linarith only [H,hn.1,hnR]
    have H := Real.log_le_log (by positivity : 0<(9/10:ℝ)*n) hn.1
    rw [Real.log_mul (by norm_num : (9/10:ℝ)≠0) (by exact_mod_cast hn0.ne'),Real.log_mul hπ.ne' hx.ne'] at H
    change log (9/10:ℝ)+X n≤log (n.primeCounting:ℝ)+L n at H
    exact div_le_div_of_nonneg_right (by linarith) hx.le
  · filter_upwards [Param.pnt_tenth_bounds,X_tendsto.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n hn hx hn0
    change (9/10:ℝ)*n≤(n.primeCounting:ℝ)*X n ∧ (n.primeCounting:ℝ)*X n≤(11/10:ℝ)*n at hn
    have hπ : 0<(n.primeCounting:ℝ) := by
      by_contra! h
      have H := mul_nonpos_of_nonpos_of_nonneg h hx.le
      have hnR : 0<(n:ℝ) := by exact_mod_cast hn0
      linarith only [H,hn.1,hnR]
    have H := Real.log_le_log (by positivity : 0<(n.primeCounting:ℝ)*X n) hn.2
    rw [Real.log_mul hπ.ne' hx.ne',Real.log_mul (by norm_num : (11/10:ℝ)≠0) (by exact_mod_cast hn0.ne')] at H
    change log (n.primeCounting:ℝ)+L n≤log (11/10:ℝ)+X n at H
    exact div_le_div_of_nonneg_right (by linarith) hx.le

#print axioms poly_m_scale
#print axioms poly_prime_scale
#print axioms poly_log_index
end Erdos983Intermediate.Growth
