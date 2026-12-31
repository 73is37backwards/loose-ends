module
public import problems.erdos_0983.lean.growth.NumericUpper
public import problems.erdos_0983.lean.growth.SampleScales
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real Finset
open scoped Topology BigOperators

theorem upper_J_bound : ∀ᶠ n:ℕ in atTop, ((Nat.log 2 n+1:ℕ):ℝ)≤exp (2*L n) := by
  filter_upwards [eventually_ge_atTop (4:ℕ),
    X_tendsto.eventually_ge_atTop (2/log 2+1)] with n hn hX
  have H := Phase.log2_bound n hn
  have H' := Nat.log_mono_right (b:=2) (show n≤4*n by omega)
  have hln : 0<X n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  change (Nat.log 2 (4*n):ℝ) ≤ (2/log 2)*exp (L n) at H
  have hE : exp (L n)=X n := Real.exp_log hln
  rw [hE] at H
  rw [show exp (2*L n)=(exp (L n))^2 by rw [←Real.exp_nat_mul]; norm_num,hE]
  push_cast
  have J : (Nat.log 2 n:ℝ)≤Nat.log 2 (4*n) := by exact_mod_cast H'
  have h2 : (0:ℝ)<log 2 := Real.log_pos (by norm_num)
  nlinarith [mul_nonneg (show 0≤X n-(2/log 2+1) by linarith) hln.le]

theorem upper_params_eventual {S : ℕ→ℝ} {t y : ℕ→ℕ}
    (hS : Tendsto S atTop atTop)
    (hsmall : Tendsto (fun n=>S n/X n) atTop (𝓝 0))
    (hY : Tendsto (fun n=>log (y n:ℝ)/S n) atTop (𝓝 0))
    (hy : ∀ᶠ n in atTop,2≤y n)
    (ht : ∀ᶠ n in atTop,(t n:ℝ)=exp (X n-S n)) :
    ∀ᶠ n in atTop,
    0<upperB n ∧ upperB n≤n ∧ 0<upperM S n ∧
    (2*y n+3)*(n/upperB n)^2≤t n/4 ∧
    upperM S n*(Nat.log 2 n+1)≤t n/4 ∧ 4*upperB n≤upperM S n ∧
    4*y n+4<t n/4 ∧ 4*y n+4≤n.primeCounting ∧
    X n-S n-3*L n-log 2≤log (upperM S n:ℝ) := by
  have hLX : Tendsto (fun n=>L n/X n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto X_tendsto).tendsto_div_nhds_zero
  have hYX : Tendsto (fun n=>log (y n:ℝ)/X n) atTop (𝓝 0) := by
    have H := hY.mul hsmall
    rw [mul_zero] at H
    apply H.congr'
    filter_upwards [hS.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hs hx
    field_simp
  have hMt : Tendsto (fun n=>X n-S n-3*L n) atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_ (X_tendsto.const_mul_atTop (by norm_num : (0:ℝ)<1/2))
    filter_upwards [X_tendsto.eventually_gt_atTop 0,hsmall.eventually_lt_const (by norm_num : (0:ℝ)<1/20),
      hLX.eventually_lt_const (by norm_num : (0:ℝ)<1/100)] with n hx hs hl
    have HS := (div_lt_iff₀ hx).mp hs
    have HL := (div_lt_iff₀ hx).mp hl
    linarith
  have hBfloor := Phase.floor_exp_lower (fun n=>3/5*X n)
    (X_tendsto.const_mul_atTop (by norm_num : (0:ℝ)<3/5))
  have hMfloor := Phase.floor_exp_lower _ hMt
  filter_upwards [eventually_gt_atTop (0:ℕ),hy,X_tendsto.eventually_ge_atTop 1000,
    hsmall.eventually_le_const (by norm_num : (0:ℝ)<1/20),
    hLX.eventually_le_const (by norm_num : (0:ℝ)<1/100),
    hYX.eventually_le_const (by norm_num : (0:ℝ)<1/100),ht,hBfloor,hMfloor,
    upper_J_bound,Param.pnt_tenth_bounds] with n hn hy' hx hs hl hY' ht' hB hM hJ hp
  have hx0 : 0<X n := by linarith
  exact upper_numeric_gates hn (show 1≤y n by omega) hx
    (by linarith [(div_le_iff₀ hx0).mp hs])
    (by linarith [(div_le_iff₀ hx0).mp hl])
    (by linarith [(div_le_iff₀ hx0).mp hY']) ht' hB hM hJ hp.1

end Erdos983Intermediate.Growth
