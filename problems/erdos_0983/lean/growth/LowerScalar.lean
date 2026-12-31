module
public import problems.erdos_0983.lean.growth.GrowthScalar
public import Mathlib.Tactic
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

noncomputable def lowerDegree (lam X S : ℝ) : ℕ := ⌊lam*X/S⌋₊
noncomputable def lowerBand (X : ℝ) (d : ℕ) : ℕ := ⌊X/((d:ℝ)*log 2)⌋₊
noncomputable def lowerWidth (η : ℝ) (B : ℕ) : ℕ := ⌊η*B⌋₊
noncomputable def lowerRadius (a X S : ℝ) : ℕ := ⌊exp (a*S^2/X)⌋₊

/-- Rounding and growth of the degree and central log-band scale. -/
theorem lower_scale_limits {S : ℕ→ℝ} {lam : ℝ} (hlam:0<lam)
    (hSt : Tendsto S atTop atTop)
    (hSX : Tendsto (fun n => S n/X n) atTop (𝓝 0)) :
    let d := fun n => lowerDegree lam (X n) (S n)
    let B := fun n => lowerBand (X n) (d n)
    Tendsto (fun n => (d n:ℝ)) atTop atTop ∧
    Tendsto (fun n => (B n:ℝ)) atTop atTop ∧
    Tendsto (fun n => (d n:ℝ)*S n/X n) atTop (𝓝 lam) ∧
    Tendsto (fun n => (B n:ℝ)*log 2/S n) atTop (𝓝 (1/lam)) := by
  let d := fun n => lowerDegree lam (X n) (S n)
  let B := fun n => lowerBand (X n) (d n)
  have hlog2 : 0<log 2 := Real.log_pos (by norm_num)
  have hSXpos : Tendsto (fun n => S n/X n) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hSX,?_⟩
    filter_upwards [hSt.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hs hx
    exact div_pos hs hx
  have inv := tendsto_inv_nhdsGT_zero.comp hSXpos
  have hraw : Tendsto (fun n => lam*X n/S n) atTop atTop := by
    have H := inv.const_mul_atTop hlam
    apply H.congr'
    exact Eventually.of_forall (fun n => by simp [div_eq_mul_inv,mul_assoc])
  have hd : Tendsto (fun n => (d n:ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro A
    filter_upwards [hraw.eventually_ge_atTop (A+1)] with n hn
    have H:=Nat.lt_floor_add_one (lam*X n/S n)
    change lam*X n/S n < (d n:ℝ)+1 at H
    linarith
  have hprod : Tendsto (fun n => (d n:ℝ)*S n/X n) atTop (𝓝 lam) := by
    have hlow : Tendsto (fun n => lam-S n/X n) atTop (𝓝 lam) := by simpa using tendsto_const_nhds.sub hSX
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    · filter_upwards [X_tendsto.eventually_gt_atTop 0,hSt.eventually_gt_atTop 0] with n hx hs
      have H := Nat.lt_floor_add_one (lam*X n/S n)
      change lam-S n/X n ≤ (d n:ℝ)*S n/X n
      apply (le_div_iff₀ hx).mpr
      change lam*X n/S n < (d n:ℝ)+1 at H
      have H' := (div_lt_iff₀ hs).mp H
      field_simp [hx.ne']
      nlinarith
    · filter_upwards [X_tendsto.eventually_gt_atTop 0,hSt.eventually_gt_atTop 0] with n hx hs
      have H : (d n:ℝ)≤lam*X n/S n := Nat.floor_le (by positivity)
      apply (div_le_iff₀ hx).mpr
      exact (le_div_iff₀ hs).mp H
  have hbraw_ratio : Tendsto (fun n => X n/((d n:ℝ)*log 2)/S n) atTop (𝓝 (1/(lam*log 2))) := by
    have H := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).div (hprod.mul_const (log 2)) (by positivity)
    apply H.congr'
    filter_upwards [hd.eventually_gt_atTop 0,hSt.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hd0 hs hx
    change (1:ℝ)/((d n:ℝ)*S n/X n*log 2)=X n/((d n:ℝ)*log 2)/S n
    field_simp [hd0.ne',hs.ne',hx.ne',hlog2.ne']
  have hbraw : Tendsto (fun n => X n/((d n:ℝ)*log 2)) atTop atTop := by
    have H := hbraw_ratio.pos_mul_atTop (by positivity) hSt
    apply H.congr'
    filter_upwards [hSt.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  have hb : Tendsto (fun n => (B n:ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro A
    filter_upwards [hbraw.eventually_ge_atTop (A+1)] with n hn
    have H:=Nat.lt_floor_add_one (X n/((d n:ℝ)*log 2))
    change X n/((d n:ℝ)*log 2)<(B n:ℝ)+1 at H
    linarith
  have hratio : Tendsto (fun n => (B n:ℝ)/S n) atTop (𝓝 (1/(lam*log 2))) := by
    have hdiff : Tendsto (fun n => X n/((d n:ℝ)*log 2)/S n - (S n)⁻¹) atTop (𝓝 (1/(lam*log 2))) := by
      simpa only [sub_zero,Pi.inv_apply] using hbraw_ratio.sub hSt.inv_tendsto_atTop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hdiff hbraw_ratio
    · filter_upwards [hSt.eventually_gt_atTop 0] with n hs
      have H := Nat.lt_floor_add_one (X n/((d n:ℝ)*log 2))
      change X n/((d n:ℝ)*log 2)<(B n:ℝ)+1 at H
      change X n/((d n:ℝ)*log 2)/S n - (S n)⁻¹ ≤ (B n:ℝ)/S n
      rw [← one_div,←sub_div]
      exact (div_le_div_iff_of_pos_right hs).mpr (by linarith)
    · filter_upwards [hSt.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0,hd.eventually_gt_atTop 0] with n hs hx hd0
      apply (div_le_div_iff_of_pos_right hs).mpr
      exact Nat.floor_le (by positivity)
  have hratio' : Tendsto (fun n => (B n:ℝ)*log 2/S n) atTop (𝓝 (1/lam)) := by
    have H := hratio.const_mul (log 2)
    convert H using 1
    · funext n; ring
    · field_simp [hlam.ne',hlog2.ne']
  exact ⟨hd,hb,hprod,hratio'⟩

#print axioms lower_scale_limits
end Erdos983Intermediate.Growth

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

theorem lower_degree_small {S : ℕ→ℝ} {lam gam : ℝ} (hlam:0<lam) (hgam:0<gam)
    (hSt : Tendsto S atTop atTop)
    (hg : ∀ᶠ n in atTop, gam*X n*L n≤S n^2) :
    Tendsto (fun n => (lowerDegree lam (X n) (S n):ℝ)/S n) atTop (𝓝 0) := by
  have H := (L_tendsto.const_mul_atTop hgam).inv_tendsto_atTop.const_mul lam
  have H' : Tendsto (fun n => lam/(gam*L n)) atTop (𝓝 0) := by simpa [div_eq_mul_inv] using H
  apply squeeze_zero' ?_ ?_ H'
  · filter_upwards [hSt.eventually_gt_atTop 0] with n hn
    positivity
  · filter_upwards [hg,X_tendsto.eventually_gt_atTop 0,L_tendsto.eventually_gt_atTop 0,
      hSt.eventually_gt_atTop 0] with n hg hx hl hs
    have H : (lowerDegree lam (X n) (S n):ℝ)≤lam*X n/S n := Nat.floor_le (by positivity)
    apply (div_le_div_iff₀ hs (mul_pos hgam hl)).mpr
    have H' := (le_div_iff₀ hs).mp H
    have H1 := mul_le_mul_of_nonneg_right H' (show 0≤gam*L n by positivity)
    have H2 := mul_le_mul_of_nonneg_left hg hlam.le
    apply le_of_mul_le_mul_right _ hs
    nlinarith only [H1,H2]

theorem lower_factorial_log {S : ℕ→ℝ} {lam gam : ℝ} (hlam:0<lam) (hgam:0<gam)
    (hSt : Tendsto S atTop atTop)
    (hg : ∀ᶠ n in atTop, gam*X n*L n≤S n^2) :
    ∀ᶠ n in atTop,
      log ((lowerDegree lam (X n) (S n)).factorial:ℝ)≤lam/(2*gam)*S n := by
  filter_upwards [hg,hSt.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0,
    L_tendsto.eventually_ge_atTop (max 1 (lam^2/gam))] with n hγ hs hx hl
  let d := lowerDegree lam (X n) (S n)
  have hL : 0<L n := by linarith [le_max_left (1:ℝ) (lam^2/gam)]
  have hlam2 : lam^2≤gam*L n := by
    have H := (div_le_iff₀ hgam).mp ((le_max_right _ _).trans hl)
    nlinarith
  have hdup : (d:ℝ)≤lam*X n/S n := Nat.floor_le (by positivity)
  have hdmul := (le_div_iff₀ hs).mp hdup
  have hd2 : (d:ℝ)^2≤X n := by
    have H := mul_self_le_mul_self (show (0:ℝ)≤(d:ℝ)*S n by positivity) hdmul
    have H1 := mul_le_mul_of_nonneg_right hlam2 (show 0≤X n by positivity)
    have H2 : lam^2*X n≤S n^2 := H1.trans (by nlinarith only [hγ])
    have H3 := mul_le_mul_of_nonneg_right H2 hx.le
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hs)
    nlinarith only [H,H3]
  change log (d.factorial:ℝ)≤lam/(2*gam)*S n
  by_cases hd:d=0
  · rw [hd]; simp; positivity
  have hdR : 0<(d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hlogd : log (d:ℝ)≤L n/2 := by
    have H := Real.log_le_log (show 0<(d:ℝ)^2 by positivity) hd2
    rw [Real.log_pow] at H
    change (2:ℝ)*log (d:ℝ) ≤ L n at H
    linarith
  have hlogfact : log (d.factorial:ℝ)≤(d:ℝ)*log (d:ℝ) := by
    have H := Real.log_le_log (show 0<(d.factorial:ℝ) by positivity)
      (show (d.factorial:ℝ)≤(d:ℝ)^d by exact_mod_cast Nat.factorial_le_pow d)
    rw [Real.log_pow] at H
    exact H
  refine hlogfact.trans ?_
  have H := mul_le_mul_of_nonneg_left hlogd hdR.le
  have H1 := mul_le_mul_of_nonneg_right hdmul hL.le
  have H2 := mul_le_mul_of_nonneg_left hγ hlam.le
  have H3 := mul_le_mul_of_nonneg_left H1 hgam.le
  have J := mul_le_mul_of_nonneg_right H hs.le
  have H4 := mul_le_mul_of_nonneg_left J (show 0≤2*gam by positivity)
  have H5 : ((d:ℝ)*log (d:ℝ)*(2*gam))*S n ≤ (lam*S n)*S n := by
    nlinarith only [H4,H3,H2]
  have hfin := le_of_mul_le_mul_right H5 hs
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (by positivity : 0<2*gam)).mpr hfin

theorem lower_radius_log_cap {lam a X S : ℝ} (hlam:0<lam) (ha:0<a)
    (hx:0<X) (hs:0<S) :
    (lowerDegree lam X S:ℝ)*log (lowerRadius a X S:ℝ)≤lam*a*S := by
  let d := lowerDegree lam X S
  let r := lowerRadius a X S
  have hd : (d:ℝ)≤lam*X/S := Nat.floor_le (by positivity)
  have hr : (r:ℝ)≤exp (a*S^2/X) := Nat.floor_le (by positivity)
  by_cases hr0:r=0
  · simp [r] at hr0
    rw [hr0,Nat.cast_zero,Real.log_zero,mul_zero]
    positivity
  have hlog : log (r:ℝ)≤a*S^2/X := by
    have J := Real.log_le_log (show 0<(r:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hr0) hr
    simpa using J
  have H := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg d)
  have H' := mul_le_mul_of_nonneg_right hd (show 0≤a*S^2/X by positivity)
  calc
    _ ≤ (d:ℝ)*(a*S^2/X) := H
    _ ≤ (lam*X/S)*(a*S^2/X) := H'
    _ = _ := by field_simp

#print axioms lower_degree_small
#print axioms lower_factorial_log
#print axioms lower_radius_log_cap
end Erdos983Intermediate.Growth

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

/-- The entropy gained by log-bin variation cancels the otherwise prohibitive
(d log(X/d)) loss in the number of ordered prime choices. -/
theorem lower_family_log {S : ℕ→ℝ} {N : ℕ→ℕ} {lam gam η ε : ℝ}
    (hlam:0<lam) (hgam:0<gam) (hη:0<η) (hη':η<1) (hε:0<ε)
    (hSt : Tendsto S atTop atTop)
    (hSX : Tendsto (fun n => S n/X n) atTop (𝓝 0))
    (hSL : Tendsto (fun n => S n/L n) atTop atTop)
    (hg : ∀ᶠ n in atTop, gam*X n*L n≤S n^2)
    (hfamily : ∀ᶠ n in atTop,
      let d:=lowerDegree lam (X n) (S n)
      let B:=lowerBand (X n) d
      let w:=lowerWidth η B
      (2:ℝ)^(d*B)*(((w+1:ℕ):ℝ)/(80*((B+w+1:ℕ):ℝ)))^d/((d*w+1:ℕ):ℝ)
        ≤ (d.factorial:ℝ)*N n) :
    ∀ᶠ n in atTop,
      let d:=lowerDegree lam (X n) (S n)
      0<N n ∧ X n-ε*S n ≤ log ((d.factorial:ℝ)*N n) := by
  let d := fun n => lowerDegree lam (X n) (S n)
  let B := fun n => lowerBand (X n) (d n)
  let w := fun n => lowerWidth η (B n)
  obtain ⟨hd,hB,_,_⟩ := lower_scale_limits hlam hSt hSX
  have hdS := lower_degree_small hlam hgam hSt hg
  have hLdiv : Tendsto (fun n=>L n/S n) atTop (𝓝 0) := by
    have H := hSL.inv_tendsto_atTop
    apply H.congr'
    exact Eventually.of_forall (fun n => by simp [div_eq_mul_inv])
  let C := log 2-log (η/240)
  have hc : 0<C := by
    have H := Real.log_neg (show 0<η/240 by positivity) (show η/240<1 by linarith)
    linarith [Real.log_pos (show (1:ℝ)<2 by norm_num)]
  have hsum : Tendsto (fun n=>(C*(d n:ℝ)+L n+log 3)/S n) atTop (𝓝 0) := by
    have H := ((hdS.const_mul C).add hLdiv).add ((tendsto_const_nhds (x:=log 3) (f:=atTop)).div_atTop hSt)
    have H' : Tendsto (fun n => C*((d n:ℝ)/S n)+L n/S n+log 3/S n) atTop (𝓝 0) := by
      simpa only [mul_zero,add_zero] using H
    apply H'.congr'
    exact Eventually.of_forall (fun n => by ring)
  filter_upwards [hfamily,hd.eventually_ge_atTop 1,hB.eventually_ge_atTop 1,
    hSt.eventually_gt_atTop 0,X_tendsto.eventually_ge_atTop 1,
    hsum.eventually (gt_mem_nhds hε)] with n hf hd1 hB1 hs hx hsum'
  let d0 := d n
  let B0 := B n
  let w0 := w n
  change (2:ℝ)^(d0*B0)*(((w0+1:ℕ):ℝ)/(80*((B0+w0+1:ℕ):ℝ)))^d0/((d0*w0+1:ℕ):ℝ)
    ≤ (d0.factorial:ℝ)*N n at hf
  let rho := ((w0+1:ℕ):ℝ)/(80*((B0+w0+1:ℕ):ℝ))
  have hrho : 0<rho := by dsimp [rho]; positivity
  have hrhoMin : η/240≤rho := by
    have hwUp : (w0:ℝ)≤η*B0 := Nat.floor_le (by positivity)
    have hwLo := Nat.lt_floor_add_one (η*B0)
    change η*(B0:ℝ)<(w0:ℝ)+1 at hwLo
    have hB0 : 1≤(B0:ℝ) := hB1
    have hwB : (w0:ℝ)≤B0 := by nlinarith [mul_nonneg (show 0≤1-η by linarith) (show 0≤(B0:ℝ) by positivity)]
    dsimp [rho]
    push_cast
    apply (le_div_iff₀ (by positivity)).mpr
    have H := mul_le_mul_of_nonneg_left (show (B0:ℝ)+w0+1≤3*B0 by linarith only [hB0,hwB]) hη.le
    linarith only [H,hwLo]
  have hlog2 : 0<log 2 := Real.log_pos (by norm_num)
  have hd0 : 0<(d0:ℝ) := by linarith only [hd1]
  have hBraw := Nat.lt_floor_add_one (X n/((d0:ℝ)*log 2))
  change X n/((d0:ℝ)*log 2)<(B0:ℝ)+1 at hBraw
  have hprodLo : X n-(d0:ℝ)*log 2≤(d0:ℝ)*B0*log 2 := by
    have H := (div_lt_iff₀ (mul_pos hd0 hlog2)).mp hBraw
    nlinarith only [H]
  have hBup : (B0:ℝ)≤X n/((d0:ℝ)*log 2) := Nat.floor_le (by positivity)
  have hprodUp : (d0:ℝ)*B0*log 2≤X n := by
    have H := (le_div_iff₀ (mul_pos hd0 hlog2)).mp hBup
    nlinarith only [H]
  have hlog2half : (1:ℝ)/2≤log 2 := by
    have H := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at H
    linarith
  have hwUp : (w0:ℝ)≤η*B0 := Nat.floor_le (by positivity)
  have hwB : (w0:ℝ)≤B0 := by nlinarith [mul_nonneg (show 0≤1-η by linarith) (show 0≤(B0:ℝ) by positivity)]
  have hden : ((d0*w0+1:ℕ):ℝ)≤3*X n := by
    push_cast
    have H := mul_le_mul_of_nonneg_left hwB hd0.le
    have H' := mul_le_mul_of_nonneg_left hlog2half (show 0≤(d0:ℝ)*B0 by positivity)
    nlinarith only [hprodUp,H,H',hx]
  have hlogden : log ((d0*w0+1:ℕ):ℝ)≤log 3+L n := by
    have H := Real.log_le_log (show 0<((d0*w0+1:ℕ):ℝ) by positivity) hden
    rw [Real.log_mul (by norm_num) (by linarith : X n≠0)] at H
    exact H
  have hNpos : 0<N n := by
    by_contra! h
    have hzero : N n=0 := by omega
    rw [hzero,Nat.cast_zero,mul_zero] at hf
    exact (not_le_of_gt (show 0<(2:ℝ)^(d0*B0)*rho^d0/((d0*w0+1:ℕ):ℝ) by positivity)) hf
  refine ⟨hNpos,?_⟩
  have hlogs := Real.log_le_log (show 0<(2:ℝ)^(d0*B0)*rho^d0/((d0*w0+1:ℕ):ℝ) by positivity) hf
  change log ((2:ℝ)^(d0*B0)*rho^d0/((d0*w0+1:ℕ):ℝ)) ≤ log ((d0.factorial:ℝ)*N n) at hlogs
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hlogs
  push_cast at hlogs
  have hlogrho := Real.log_le_log (show 0<η/240 by positivity) hrhoMin
  have H := mul_le_mul_of_nonneg_left hlogrho hd0.le
  have Hsum := (div_lt_iff₀ hs).mp hsum'
  change C*(d0:ℝ)+L n+log 3 < ε*S n at Hsum
  change X n-ε*S n≤log ((d0.factorial:ℝ)*N n)
  dsimp [C] at Hsum
  push_cast at hlogden
  nlinarith only [hlogs,hprodLo,hlogden,H,Hsum]

/-- The entire prime pool lies below exp(((1+η)/lam+ε)S). -/
theorem lower_pool_log {S : ℕ→ℝ} {M : ℕ→ℕ} {lam η ε : ℝ}
    (hlam:0<lam) (hη:0<η) (hε:0<ε)
    (hSt:Tendsto S atTop atTop)
    (hSX:Tendsto (fun n=>S n/X n) atTop (𝓝 0))
    (hpool:∀ᶠ n in atTop,
      let d:=lowerDegree lam (X n) (S n)
      let B:=lowerBand (X n) d
      let w:=lowerWidth η B
      M n≤2^(B+w+1)) :
    ∀ᶠ n in atTop, log (M n:ℝ)≤((1+η)/lam+ε)*S n := by
  let d := fun n => lowerDegree lam (X n) (S n)
  let B := fun n => lowerBand (X n) (d n)
  let w := fun n => lowerWidth η (B n)
  obtain ⟨_,_,_,hratio⟩ := lower_scale_limits hlam hSt hSX
  have H := (hratio.const_mul (1+η)).add (tendsto_const_nhds (x:=log 2) (f:=atTop) |>.div_atTop hSt)
  have H' : Tendsto (fun n=>(1+η)*((B n:ℝ)*log 2/S n)+log 2/S n) atTop (𝓝 ((1+η)/lam)) := by
    simp only [add_zero] at H
    rw [show (1+η)*(1/lam)=(1+η)/lam by ring] at H
    exact H
  filter_upwards [hpool,hSt.eventually_gt_atTop 0,H'.eventually (gt_mem_nhds (show (1+η)/lam < (1+η)/lam+ε by linarith))] with n hp hs hh
  have hw : (w n:ℝ)≤η*B n := Nat.floor_le (by positivity)
  have Hle : ((B n+w n+1:ℕ):ℝ)*log 2≤((1+η)/lam+ε)*S n := by
    have H := (div_lt_iff₀ hs).mp (show ((1+η)*((B n:ℝ)*log 2)+log 2)/S n < (1+η)/lam+ε by
      calc
        _ = (1+η)*((B n:ℝ)*log 2/S n)+log 2/S n := by ring
        _ < _ := hh)
    push_cast
    have J := mul_le_mul_of_nonneg_right hw (Real.log_pos (show (1:ℝ)<2 by norm_num)).le
    nlinarith only [H,J]
  by_cases hM:M n=0
  · rw [hM,Nat.cast_zero,Real.log_zero]; positivity
  have hpR : (M n:ℝ)≤(2:ℝ)^(B n+w n+1) := by exact_mod_cast hp
  have Hlog := Real.log_le_log (show 0<(M n:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hM) hpR
  rw [Real.log_pow] at Hlog
  exact Hlog.trans Hle

#print axioms lower_family_log
#print axioms lower_pool_log
end Erdos983Intermediate.Growth
