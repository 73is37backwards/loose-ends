module
public import problems.erdos_0983.lean.Lower
public import problems.erdos_0983.lean.phase.Parameters
public import problems.erdos_0983.lean.phase.FiniteUpper
public import problems.erdos_0983.lean.phase.Bad
public import problems.erdos_0983.lean.phase.Scalar
public import problems.erdos_0983.lean.phase.TailRate
public import problems.erdos_0983.lean.phase.CofactorLower
public import problems.erdos_0983.lean.phase.PrimeAttachment
@[expose] public section

namespace Erdos983Intermediate.Phase
open Filter Real
open scoped Topology

/-- Upper asymptotic in the super-polylogarithmic-excess range. -/
theorem phase_upper_eventual (S : ℕ→ℝ) (k : ℕ→ℕ) (e : ℝ)
    (he : 0<e) (he' : e<1)
    (hSL : Tendsto (fun n => S n/L n) atTop atTop)
    (hS2 : Tendsto (fun n => S n^2/(log (S n)*log n)) atTop (𝓝 0))
    (hk : ∀ᶠ n in atTop, n.primeCounting<k n)
    (htEq : ∀ᶠ n : ℕ in atTop, (excess n (k n):ℝ)=(n:ℝ)*exp (-S n))
    (hmert : PublishedMertensUpper) :
    ∀ᶠ n in atTop, (f (k n) n:ℝ)/F (S n) (L n) ≤ 1+e := by
  let G := fun n => F (S n) (L n)
  let r := fun n => Param.phaseR e (G n)
  let u := fun n => Param.phaseU e (G n)
  let a := ⌈16/e⌉₊
  let b := fun n => r n/a+1
  let j := fun n => r n/2+1
  let K := fun n => Param.phaseK e (S n)
  let t := fun n => excess n (k n)
  let M := 32*((a:ℝ)+2)
  have haR : 16/e ≤ (a:ℝ) := Nat.le_ceil _
  have ha : 0<a := by
    have H : 0<(a:ℝ) := lt_of_lt_of_le (by positivity) haR
    exact_mod_cast H
  have hM : 16*((a:ℝ)+2)<M := by
    have hna : (0:ℝ)≤a := Nat.cast_nonneg _
    dsimp [M]
    linarith
  have hM0 : 0<M := by positivity
  have hS := Param.phase_S_atTop hSL
  have hG := Param.phaseScale_atTop hSL
  have hsmall := Param.phase_S_div_log_n_small hSL hS2
  have hSG := Param.phaseScale_mul_small hSL hS2
  have h4L := Param.phase_S_ge_four_L hSL
  have hbud := Param.phase_budgets he he' haR hSL
  have hprimes := Param.phaseScale_prime_budget he he' hSL hS2
  have ht : ∀ᶠ n : ℕ in atTop, (n:ℝ)*exp (-S n)≤t n := htEq.mono fun _ h => h.ge
  have hb : ∀ᶠ n in atTop, (b n:ℝ)≤S n :=
    hbud.mono (fun _ h => h.2.2.2.2.2.2.2.1)
  have hsize := density_size_gate M a hM hS h4L hb
  have htotal := density_total_gate ht hsmall
  have hRG : ∀ᶠ n in atTop, (r n:ℝ)≤S n ∧ (j n:ℝ)≤S n ∧ (K n:ℝ)≤G n := by
    filter_upwards [hbud] with n hn
    obtain ⟨hr,hu,hb,hj,hK,hrS,huS,hbS,hjS,hKS,h1,h2,h3,h4,h5,hrF,hjF,hKF⟩ := hn
    exact ⟨hrS,hjS,hKF⟩
  have hsupport := support_size_gate M hM0 hS (hG.eventually_ge_atTop 1) hRG hSG ht
  have hbands := lb_primeband M hM0 hS Param.prime_band_from_PNT
  have hu : ∀ᶠ n in atTop, (1+e/2)*R (S n) (L n)≤((u n+1:ℕ):ℝ) := by
    filter_upwards with n
    have H := Nat.lt_floor_add_one ((1+e/2)*G n)
    have H' := mul_le_mul_of_nonneg_left (le_max_left (R (S n) (L n)) (4*S n/log (S n)))
      (show 0≤1+e/2 by linarith)
    change (1+e/2)*R (S n) (L n) ≤ (u n+1:ℕ)
    push_cast
    exact H'.trans H.le
  have hK : ∀ᶠ n in atTop, (1+e/2)*(S n/log (S n))≤((K n+1:ℕ):ℝ) := by
    filter_upwards with n
    have H := Nat.lt_floor_add_one ((1+e/2)*S n/log (S n))
    change (1+e/2)*(S n/log (S n)) ≤ (K n+1:ℕ)
    push_cast
    rw [← mul_div_assoc]
    exact H.le
  have hbad := phaseBad_eventual e M he he' hM0 hS hSL hu hK hmert ht hsmall
  have hY := y_tendsto M hM0 hS
  filter_upwards [hbud,hprimes,hsize,htotal,hsupport,hbands,hbad,hk,hG.eventually_gt_atTop 0,
    hY.eventually_ge_atTop 1] with n hbud' hp hsize' htotal' hsup' hband' hbad' hk' hG' hy'
  obtain ⟨hrpos,hupos,hbpos,hjpos,hKpos,hrS,huS,hbS,hjS,hKS,hbud1,hbud2,hbud3,hbud4,hbud5,hrF,hjF,hKF⟩ := hbud'
  obtain ⟨hD,hM1,hM2⟩ := hsize'
  obtain ⟨hm,hcap⟩ := htotal'
  obtain ⟨hsmooth,hsupp⟩ := hsup'
  have hy : 0<y M S n := by exact_mod_cast (show (0:ℝ)<y M S n by linarith)
  have hrn : r n≤n.primeCounting := hp
  have hcap' : (Nat.log 2 (4*n))^2*(4*n) ≤ (t n/4)*D S n := by simpa [Nat.mul_comm] using hcap
  have hrsup : j n*r n*(T M S K n)^3 ≤ t n/4 := by
    have hrpos' : 0<r n := hrpos
    have hrpow : r n ≤ (r n)^3 := le_self_pow₀ (by omega) (by decide)
    apply le_trans _ hsupp
    rw [mul_pow]
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (j n) (Nat.mul_le_mul_right ((T M S K n)^3) hrpow)
  have hsizeFin : n.primeCounting+j n*r n*(T M S K n)^3+t n/4+t n/4+r n*T M S K n ≤ k n := by
    have hsum : t n/4+t n/4+t n/4+t n/4 ≤ t n := by omega
    have htn : n.primeCounting+t n=k n := by dsimp [t,excess]; omega
    omega
  have hUniv := finite_upper_phase (n:=n) (k:=k n) (y:=y M S n) (u:=u n) (K:=K n)
    (r:=r n) (j:=j n) (s:=a) (t:=b n) (m:=t n/4) (E:=t n/4)
    (D:=D S n) (Lb:=lb M S n) (T:=T M S K n)
    hy hjpos ha hbpos hm hD hbud3 hbud4 hbud5 hbud1 hbud2 hrn
    hbad' (by rfl) hsizeFin hcap' hM1 hM2 (fun P hP _ => hband' P hP)
  have hf : (f (k n) n:ℝ)≤r n := by exact_mod_cast f_le hUniv
  change 0<G n at hG'
  have hrup : (r n:ℝ)≤(1+e)*G n := Nat.floor_le (mul_nonneg (by linarith) hG'.le)
  exact (div_le_iff₀ hG').mpr (hf.trans hrup)

end Erdos983Intermediate.Phase

namespace Erdos983Intermediate.Phase
open Filter Real
open scoped Topology

/-- Both distinct-prime-factor and disjoint-cofactor lower bounds are
asymptotically attained on their respective scales. -/
theorem phase_lower_eventual (S : ℕ→ℝ) (k : ℕ→ℕ) (e : ℝ)
    (he : 0<e) (he' : e<1/4)
    (hSL : Tendsto (fun n => S n/L n) atTop atTop)
    (hS2 : Tendsto (fun n => S n^2/(log (S n)*log n)) atTop (𝓝 0))
    (hk : ∀ᶠ n in atTop, n.primeCounting<k n)
    (htEq : ∀ᶠ n : ℕ in atTop, (excess n (k n):ℝ)=(n:ℝ)*exp (-S n))
    (hmert : Param.PublishedTwoSidedMertens) :
    ∀ᶠ n in atTop, 1-e ≤ (f (k n) n:ℝ)/F (S n) (L n) := by
  let m := fun n => ⌊(1-e/2)*R (S n) (L n)⌋₊
  have hS := Param.phase_S_atTop hSL
  have hF := Param.phaseScale_atTop hSL
  have hR := Param.phase_R_atTop hSL
  have hSsmall := Param.phase_S_div_log_n_small hSL hS2
  have hSbound := Param.phase_S_rpow_bound hSL hS2
  have hRpos : ∀ᶠ n in atTop, 0<R (S n) (L n) := by
    exact hR.eventually_gt_atTop 0
  have hm2 : ∀ᶠ n in atTop, 2≤m n := by
    have H := hR.const_mul_atTop (show 0<1-e/2 by linarith)
    filter_upwards [H.eventually_ge_atTop 2] with n hn
    apply Nat.le_floor
    simpa [Function.comp_apply,Param.L,L,R] using hn
  have hmUpper : ∀ᶠ n in atTop, (m n:ℝ)≤(1-e/2)*R (S n) (L n) :=
    hRpos.mono (fun n h => Nat.floor_le (mul_nonneg (by linarith) h.le))
  have hmCap : ∀ᶠ n in atTop, (m n:ℝ)≤(log n)^(3/5:ℝ) := by
    filter_upwards [hSbound,hmUpper,hS.eventually_gt_atTop 0,
      (tendsto_log_atTop.comp hSL).eventually_ge_atTop 1] with n hSb hmU hSn hlog
    have hlog' : 1≤log (S n/L n) := hlog
    have hRS : R (S n) (L n)≤S n := by
      unfold R
      exact div_le_self hSn.le hlog'
    have hR0 : 0≤R (S n) (L n) := div_nonneg hSn.le (by linarith)
    have H : (1-e/2)*R (S n) (L n)≤R (S n) (L n) := by nlinarith
    exact hmU.trans (H.trans (hRS.trans hSb))
  have hRate := harmonic_rate_lower (m:=m) (e/2) (1/10)
    (by linarith) (by linarith) (by norm_num) hS hSL
    (by filter_upwards [hm2,hmUpper] with n hm2' hmU; exact ⟨by omega,hmU⟩)
  have hTail := Param.omega_tail_phase_lower m hm2 hmCap hmert
  have hlower1 : ∀ᶠ n in atTop, (1-e/2)*R (S n) (L n) < (f (k n) n:ℝ) := by
    filter_upwards [hRate,hTail,hm2,hk,htEq] with n hrate htail hm2' hk' htEq'
    have hcnt : excess n (k n) ≤ ((Finset.Icc 1 n).filter
        (fun a => m n < a.primeFactors.card)).card := by
      have H : (excess n (k n):ℝ)≤((Finset.Icc 1 n).filter
          (fun a => m n<a.primeFactors.card)).card := by
        rw [htEq']
        exact hrate.trans (by simpa [L] using htail)
      exact_mod_cast H
    have h := lower_bound hk' (show 1≤m n by omega) hcnt
    have H : (m n:ℝ)+1≤(f (k n) n:ℝ) := by exact_mod_cast h
    exact (Nat.lt_floor_add_one ((1-e/2)*R (S n) (L n))).trans_le H
  have hDouble := eventual_double_cofactor_lower S k (e/2) (by linarith) (by linarith)
    hSL hSsmall hk htEq
  have hNorm := lowerS_normalized S (e/2) (by linarith) (by linarith) hS
  have hCoef : 1-e<1-e/2 := by linarith
  filter_upwards [hlower1,hDouble,hNorm.eventually (lt_mem_nhds hCoef),
    hRpos,hS.eventually_gt_atTop 1,hF.eventually_gt_atTop 0] with n h1 h2 h3 hR' hS' hF'
  have hL2 : 0<S n/log (S n) := div_pos (by linarith) (Real.log_pos hS')
  have h3' : 1-e<(Param.lowerS (e/2) (S n):ℝ)/(S n/log (S n)) := h3
  have h3mul := (lt_div_iff₀ hL2).mp h3'
  have hDoubleR : (4:ℝ)*(Param.lowerS (e/2) (S n):ℝ) < (f (k n) n:ℝ) := by exact_mod_cast h2
  have H1 : (1-e)*R (S n) (L n) ≤ (f (k n) n:ℝ) := by
    nlinarith [mul_nonneg he.le hR'.le]
  have H2 : (1-e)*(4*S n/log (S n)) ≤ (f (k n) n:ℝ) := by
    rw [mul_div_assoc]
    nlinarith only [h3mul,hDoubleR]
  have H : (1-e)*F (S n) (L n) ≤ (f (k n) n:ℝ) := by
    unfold F
    rw [mul_max_of_nonneg _ _ (by linarith : 0≤1-e)]
    exact max_le H1 H2
  exact (le_div_iff₀ hF').mpr H

end Erdos983Intermediate.Phase
