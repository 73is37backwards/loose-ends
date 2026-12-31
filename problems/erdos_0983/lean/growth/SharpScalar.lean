module
public import problems.erdos_0983.lean.growth.GrowthScalar
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

/-- AM–GM for one surviving cofactor per pair of largest prime labels.
Unlike the same-prime pair estimate, this has a single square-root term. -/
theorem two_label_margin {X S U B1 B2 : ℝ} (hZ : 0<B2+log 2)
    (hU : 0≤U) (hX : 0≤X-3*S) (hB : B1≤3*S) :
    2*sqrt (U*(X-3*S))-S-U-log 2 ≤
      B2-S+U*(X-B1-B2)/(B2+log 2) := by
  let z := B2+log 2
  have hL : 0≤log (2:ℝ) := Real.log_nonneg (by norm_num)
  have hc : 0≤U*(X-B1+log 2) := by
    exact mul_nonneg hU (by linarith)
  let q := sqrt (U*(X-B1+log 2))
  have hs : q^2=U*(X-B1+log 2) := Real.sq_sqrt hc
  have hcmp : sqrt (U*(X-3*S))≤q := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (by linarith) hU
  have he : 2*q≤z+U*(X-B1+log 2)/z := by
    rw [show z+U*(X-B1+log 2)/z=(z^2+U*(X-B1+log 2))/z by field_simp [hZ.ne']]
    apply (le_div_iff₀ hZ).mpr
    nlinarith [sq_nonneg (z-q)]
  have heq : B2-S+U*(X-B1-B2)/(B2+log 2)=z+U*(X-B1+log 2)/z-S-U-log 2 := by
    dsimp [z]
    field_simp [hZ.ne']
    ring
  rw [heq]
  linarith

/-- Normalized surplus exponent for the two-label sampling regime. -/
theorem asymptotic_two_label_margin {S U Y : ℕ→ℝ} {C c : ℝ}
    (hC : 1/4<C)
    (hS : Tendsto S atTop atTop)
    (hsmall : Tendsto (fun n=>S n/X n) atTop (𝓝 0))
    (hLS : Tendsto (fun n=>L n/S n) atTop (𝓝 0))
    (hUS : Tendsto (fun n=>U n/H S n) atTop (𝓝 C))
    (hYS : Tendsto (fun n=>Y n/S n) atTop (𝓝 0)) :
    Tendsto (fun n=>(2*sqrt (U n*(X n-3*S n))-S n-U n-log 2-c*(Y n+L n+1))/S n)
      atTop (𝓝 (2*sqrt C-1)) := by
  have hX1 : Tendsto (fun n=>1-3*(S n/X n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (hsmall.const_mul 3)
  have hQ : Tendsto (fun n=>U n*(X n-3*S n)/(S n)^2) atTop (𝓝 C) := by
    have H' := hUS.mul hX1
    rw [mul_one] at H'
    apply H'.congr'
    filter_upwards [hS.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hn hx
    dsimp [H]
    field_simp
  have hUp : ∀ᶠ n in atTop, 0≤U n := by
    filter_upwards [hUS.eventually (lt_mem_nhds (show (0:ℝ)<C by linarith)),
      hS.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n h hn hx
    change 0<U n/(S n^2/X n) at h
    exact le_of_lt (by simpa using (lt_div_iff₀ (show 0<S n^2/X n by positivity)).mp h)
  have hX3 : ∀ᶠ n in atTop, 0≤X n-3*S n := by
    filter_upwards [hsmall.eventually_lt_const (by norm_num: (0:ℝ)<1/3),
      X_tendsto.eventually_gt_atTop 0] with n h hx
    have H' := (div_lt_iff₀ hx).mp h
    linarith
  have hSq : Tendsto (fun n=>sqrt (U n*(X n-3*S n))/S n) atTop (𝓝 (sqrt C)) := by
    apply hQ.sqrt.congr'
    filter_upwards [hS.eventually_gt_atTop 0,hUp,hX3] with n hn hu hx
    rw [Real.sqrt_div (mul_nonneg hu hx),Real.sqrt_sq_eq_abs,abs_of_pos hn]
  have hUsmall : Tendsto (fun n=>U n/S n) atTop (𝓝 0) := by
    have H' := hUS.mul hsmall
    rw [mul_zero] at H'
    apply H'.congr'
    filter_upwards [hS.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hn hx
    dsimp [H]
    field_simp
  have hInv := hS.inv_tendsto_atTop
  have hConst : Tendsto (fun n=>log 2/S n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hInv.const_mul (log 2)
  have hT := ((((hSq.const_mul 2).sub (tendsto_const_nhds (x:=(1:ℝ)))).sub hUsmall).sub hConst).sub
    (((hYS.add hLS).add hInv).const_mul c)
  simp only [mul_zero,add_zero,sub_zero] at hT
  apply hT.congr'
  filter_upwards [hS.eventually_gt_atTop 0] with n hn
  simp only [Pi.inv_apply]
  field_simp

/-- The uniform two-label margin supplies the finite edge/vertex density gate. -/
theorem single_gate {n P Q m D : ℕ} {S A K : ℝ}
    (hn : 0<n) (hP : 0<P) (hQ : 0<Q) (hm : 0<m) (hD : 0<D)
    (hQP : Q≤P) (hK : 1≤K)
    (hX : 0≤log (n:ℝ)-3*S)
    (hB : log (P:ℝ)≤3*S)
    (hsize : log (n:ℝ)-S-A ≤ log (m:ℝ))
    (hmargin : log 8+log (D:ℝ)+A <
      2*sqrt (log K*(log (n:ℝ)-3*S))-S-log K-log 2) :
    2*(D:ℝ)*(2*(P:ℝ)+2*(Q:ℝ)) <
      (m:ℝ)*exp (-(1-log K/log (2*(Q:ℝ)))*(log (n:ℝ)-log (P:ℝ)-log (Q:ℝ))) := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hPR : 0<(P:ℝ) := by exact_mod_cast hP
  have hQR : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hDR : 0<(D:ℝ) := by exact_mod_cast hD
  have hQ1 : 1≤(Q:ℝ) := by exact_mod_cast hQ
  have hZ : 0<log (Q:ℝ)+log 2 := by
    linarith [Real.log_nonneg hQ1,Real.log_pos (by norm_num : (1:ℝ)<2)]
  have H := two_label_margin (X:=log (n:ℝ)) (S:=S) (U:=log K)
    (B1:=log (P:ℝ)) (B2:=log (Q:ℝ)) hZ (Real.log_nonneg hK) hX hB
  have hQP' : (Q:ℝ)≤P := by exact_mod_cast hQP
  have HC : 2*(D:ℝ)*(2*(P:ℝ)+2*(Q:ℝ))≤8*(D:ℝ)*(P:ℝ) := by nlinarith
  refine HC.trans_lt ?_
  have hE : log 8+log (D:ℝ)+log (P:ℝ) <
      log (m:ℝ) - (1-log K/(log (Q:ℝ)+log 2))*(log (n:ℝ)-log (P:ℝ)-log (Q:ℝ)) := by
    have H' : log (m:ℝ) - (1-log K/(log (Q:ℝ)+log 2))*(log (n:ℝ)-log (P:ℝ)-log (Q:ℝ)) =
      log (m:ℝ)-log (n:ℝ)+log (P:ℝ)+log (Q:ℝ)+log K*(log (n:ℝ)-log (P:ℝ)-log (Q:ℝ))/(log (Q:ℝ)+log 2) := by ring
    rw [H']
    linarith only [hmargin,H,hsize]
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) hPR.ne',Real.log_mul (by norm_num) hDR.ne',
    Real.log_mul hmR.ne' (by positivity),Real.log_exp,Real.log_mul (by norm_num) hQR.ne',
    add_comm (log (2:ℝ))]
  linarith

/-- For intermediate largest-prime bands p>exp(3S), the previous
same-label pair count is ample even below the old coefficient 1/2. -/
theorem medium_pair_gate {n P m r : ℕ} {S A K : ℝ}
    (hn : 0<n) (hP : 0<P) (hm : 0<m) (hr : 0<r) (hPn : P≤n)
    (hK : 1≤K) (hB : 3*S-log 2≤log (P:ℝ))
    (hsize : log (n:ℝ)-S-A ≤ log (m:ℝ))
    (hmargin : log 8+2*log (r:ℝ)+2*A<S-log 2) :
    8*(P:ℝ)*(r:ℝ)^2 < (m:ℝ)^2*pairV n P K := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hPR : 0<(P:ℝ) := by exact_mod_cast hP
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hrR : 0<(r:ℝ) := by exact_mod_cast hr
  have hP1 : 1≤(P:ℝ) := by exact_mod_cast hP
  have hPnR : (P:ℝ)≤n := by exact_mod_cast hPn
  have hZ : 0<log (P:ℝ)+log 2 := by
    linarith [Real.log_nonneg hP1,Real.log_pos (by norm_num : (1:ℝ)<2)]
  have hrem : 0≤2*log K*(log (n:ℝ)-log (P:ℝ))/(log (P:ℝ)+log 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hK))
      (sub_nonneg.mpr (Real.log_le_log hPR hPnR))) hZ.le
  have hE : log 8+log (P:ℝ)+2*log (r:ℝ) <
      2*log (m:ℝ)-(1-log K/(log (P:ℝ)+log 2))*2*(log (n:ℝ)-log (P:ℝ)) := by
    have H' : 2*log (m:ℝ)-(1-log K/(log (P:ℝ)+log 2))*2*(log (n:ℝ)-log (P:ℝ)) =
      2*log (m:ℝ)-2*(log (n:ℝ)-log (P:ℝ))+
        2*log K*(log (n:ℝ)-log (P:ℝ))/(log (P:ℝ)+log 2) := by ring
    rw [H']
    linarith only [hsize,hmargin,hB,hrem]
  apply (Real.log_lt_log_iff (by positivity) (by unfold pairV; positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hPR.ne',
    Real.log_pow,Real.log_mul (by positivity) (by unfold pairV; positivity),Real.log_pow]
  unfold pairV
  rw [Real.log_exp,Real.log_mul (by norm_num) hPR.ne',add_comm (log (2:ℝ))]
  norm_num
  linarith

/-- The positive normalized surplus dominates the logarithmic degree target. -/
theorem sharp_single_margin_eventual {S U Y : ℕ→ℝ} {D : ℕ→ℕ} {C δ : ℝ}
    (hC : 1/4<C) (hδ : 0<δ) (hδC : 2*δ<2*sqrt C-1)
    (hS : Tendsto S atTop atTop)
    (hsmall : Tendsto (fun n=>S n/X n) atTop (𝓝 0))
    (hLS : Tendsto (fun n=>L n/S n) atTop (𝓝 0))
    (hUS : Tendsto (fun n=>U n/H S n) atTop (𝓝 C))
    (hYS : Tendsto (fun n=>Y n/S n) atTop (𝓝 0))
    (hDlog : ∀ᶠ n in atTop,log (D n:ℝ)≤δ*S n)
    (hY0 : ∀ᶠ n in atTop,0≤Y n) :
    ∀ᶠ n in atTop, log 8+log (D n:ℝ)+(5*L n+log 2) <
      2*sqrt (U n*(X n-3*S n))-S n-U n-log 2 := by
  have H := asymptotic_two_label_margin (c:=100) hC hS hsmall hLS hUS hYS
  filter_upwards [H.eventually_const_lt hδC,hS.eventually_gt_atTop 0,hDlog,hY0,
    L_tendsto.eventually_ge_atTop 1] with n hh hs hd hy hl
  have hh' := (lt_div_iff₀ hs).mp hh
  have h8 : log (8:ℝ)≤7 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have h2 : log (2:ℝ)≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hh',hd,hy,hl,h8,h2,mul_pos hδ hs]

/-- At p>exp(3S), the same-prime pair margin is asymptotically positive
for every fixed multiplier of the sample size. -/
theorem sharp_medium_margin_eventual {S : ℕ→ℝ} (R0 : ℕ) (hR0 : 0<R0)
    (y : ℕ→ℕ) (hS : Tendsto S atTop atTop)
    (hLS : Tendsto (fun n=>L n/S n) atTop (𝓝 0))
    (hYS : Tendsto (fun n=>log (y n:ℝ)/S n) atTop (𝓝 0))
    (hy : ∀ᶠ n in atTop,0<y n) :
    ∀ᶠ n in atTop, log 8+2*log ((R0*y n:ℕ):ℝ)+2*(5*L n+log 2) < S n-log 2 := by
  have hR : 0<(R0:ℝ) := by exact_mod_cast hR0
  filter_upwards [hS.eventually_ge_atTop (100*(|log (R0:ℝ)|+10)),
    hLS.eventually_le_const (by norm_num : (0:ℝ)<1/100),
    hYS.eventually_le_const (by norm_num : (0:ℝ)<1/100),hy] with n hs hl hY hy'
  have hs0 : 0<S n := by linarith [abs_nonneg (log (R0:ℝ))]
  have hl' := (div_le_iff₀ hs0).mp hl
  have hY' := (div_le_iff₀ hs0).mp hY
  have hyR : 0<(y n:ℝ) := by exact_mod_cast hy'
  have h8 : log (8:ℝ)≤7 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have h2 : log (2:ℝ)≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  push_cast
  rw [Real.log_mul hR.ne' hyR.ne']
  linarith only [hs,hl',hY',h8,h2,le_abs_self (log (R0:ℝ)),abs_nonneg (log (R0:ℝ))]

#print axioms sharp_single_margin_eventual
#print axioms sharp_medium_margin_eventual
#print axioms single_gate
#print axioms medium_pair_gate
#print axioms two_label_margin
#print axioms asymptotic_two_label_margin
end Erdos983Intermediate.Growth
