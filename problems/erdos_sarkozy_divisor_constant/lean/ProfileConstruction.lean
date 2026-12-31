module
public import problems.erdos_sarkozy_divisor_constant.lean.TiltedLimits
@[expose] public section

namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Topology

theorem sample_tilt_log_size (hm:PublishedMertens) {a v:ℝ} (ha:IsRoot a)
    (hv:0≤v) (hv1:v<1) :
    ∀ᶠ n in atTop,meanSum (samplePool v n) (profileTilted (profileTilt a n)) (fun p=>log (p:ℝ))/log n≤1/8 := by
  obtain ⟨C,hC,hM⟩:=hm.2
  have hscale : Tendsto (fun n=>C*exp (-(1-v)*ell n)) atTop (𝓝 0) := by
    have H:=ell_top.const_mul_atTop (show 0<1-v by linarith only [hv1])
    have J:=Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp H)
    have K:=J.const_mul C
    simpa only [mul_zero, Function.comp_apply, neg_mul] using K
  filter_upwards [eventually_ge_atTop (3:ℕ),hscale.eventually_le_const (by norm_num : (0:ℝ)<1/8)] with n hn hsmall
  have hL:=ell_pos_of_three_le hn
  have hlogn:0<log (n:ℝ):=Real.log_pos (by exact_mod_cast (show 1<n by omega))
  let P:=samplePool v n
  let r:=profileTilt a n
  let z:=primeCut (v*ell n)
  have hz:2≤z:=primeCut_ge_two (mul_nonneg hv hL.le)
  have hzp:0<(z:ℝ):=by exact_mod_cast (show 0<z by omega)
  have hzlog : log (z:ℝ)≤exp (v*ell n) := by
    have H := Real.log_le_log hzp (Nat.floor_le (Real.exp_nonneg _): (z:ℝ)≤exp (exp (v*ell n)))
    rwa [Real.log_exp] at H
  have H : meanSum P (profileTilted r) (fun p=>log (p:ℝ))≤primeLogHarmonic z := by
    unfold meanSum primeLogHarmonic
    calc
      _≤∑ p∈P,log (p:ℝ)/p := by
        apply sum_le_sum
        intro p h
        have hp:=samplePool_mem hn hv hv1.le h
        have hr:=profileTilt_bounds ha hn hv hv1.le h
        have hp0:0<(p:ℝ):=by exact_mod_cast hp.1.pos
        have hw : profileTilted r p≤1/(p:ℝ) := by
          unfold profileTilted
          apply (div_le_div_iff₀ (add_pos hp0 hr.1 : 0<(p:ℝ)+r p) hp0).mpr
          dsimp [r]
          nlinarith only [mul_nonneg (sub_nonneg.mpr hr.2) hp0.le,hr.1]
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hw (Real.log_nonneg (by exact_mod_cast hp.1.pos))
      _≤_ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p hp _=>
        div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos)) (by positivity))
  apply le_trans (div_le_div_of_nonneg_right (H.trans ((hM z hz).trans (mul_le_mul_of_nonneg_left hzlog hC.le))) hlogn.le)
  have heq : C*exp (v*ell n)/log n=C*exp (-(1-v)*ell n) := by
    rw [←Real.exp_log hlogn,mul_div_assoc,←Real.exp_sub]
    change C*exp (v*ell n-ell n)=_
    congr 2
    ring
  rwa [heq]

theorem sample_tilt_tail_large (hm:PublishedMertens) {a v η:ℝ} (ha:IsRoot a)
    (hη:0<η) (hη1:η≤1/2) (hv:1-η<v) (hv1:v≤1) :
    ∀ᶠ n in atTop,8≤meanSum (samplePool v n) (profileTilted (profileTilt a n)) (sampleTail η n) := by
  have hv0:0≤v:=by linarith only [hη1,hv]
  have hq0:0≤1-η:=by linarith only [hη1]
  have hq1:1-η≤1:=by linarith only [hη]
  have H:= (sample_tilt_mean_one hm ha hv0 hv1).sub (sample_tilt_mean_one hm ha hq0 hq1)
  have hc : 0<profileCum a v-profileCum a (1-η) := by
    unfold profileCum
    have ha0:0<a:=by linarith only [ha.1]
    have J := Real.exp_lt_exp.mpr (show -2+a*(1-η)< -2+a*v by linarith only [mul_lt_mul_of_pos_left hv ha0])
    rw [←sub_div]
    exact div_pos (by linarith only [J]) ha0
  let c:=(profileCum a v-profileCum a (1-η))/2
  have hc0:0<c:=by dsimp [c]; linarith only [hc]
  have hc1:c<profileCum a v-profileCum a (1-η):=by dsimp [c]; linarith only [hc]
  filter_upwards [H.eventually (lt_mem_nhds hc1),ell_top.eventually_ge_atTop (8/c),eventually_ge_atTop (3:ℕ)] with n hmean hLc hn
  have hL:=ell_pos_of_three_le hn
  let P:=samplePool v n
  let Q:=samplePool (1-η) n
  let w:=profileTilted (profileTilt a n)
  have hQP : Q⊆P := primeSet_mono (mul_nonneg hq0 hL.le) (mul_le_mul_of_nonneg_right hv.le hL.le)
  have hw:=profileTilted_bounds (fun p hp=>(samplePool_mem hn hv0 hv1 hp).1.pos)
    (fun p hp=>(profileTilt_bounds ha hn hv0 hv1 hp).1)
  have hDiff : meanSum P w (fun _=>1)-meanSum Q w (fun _=>1)≤meanSum P w (sampleTail η n) := by
    unfold meanSum
    simp only [one_mul]
    rw [←sum_sdiff hQP,add_sub_cancel_right]
    calc
      _=∑ p∈P\Q,sampleTail η n p*w p := by
        apply sum_congr rfl
        intro p hp
        have hP:= (mem_sdiff.mp hp).1
        have H := (mem_primeSet_iff (mul_nonneg hv0 hL.le)).mp hP
        have hQ:= (mem_sdiff.mp hp).2
        have J : (1-η)*ell n<ell p := by
          by_contra! h
          exact hQ ((mem_primeSet_iff (mul_nonneg hq0 hL.le)).mpr ⟨H.1,H.2.1,h⟩)
        have K := (le_div_iff₀ hL).mpr J.le
        simp [sampleTail,sampleCoordinate,K]
      _≤_ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _=>mul_nonneg (by unfold sampleTail; split <;> norm_num) (hw p hp).1)
  have hmean' : c*ell n<meanSum P w (fun _=>1)-meanSum Q w (fun _=>1) := by
    apply (lt_div_iff₀ hL).mp
    rwa [sub_div]
  have H8 : 8≤ell n*c := (div_le_iff₀ hc0).mp hLc
  linarith only [hDiff,hmean',H8]

theorem sample_tilt_variance_small (hm:PublishedMertens) {a v η:ℝ} (ha:IsRoot a)
    (hv:0≤v) (hv1:v≤1) (hη:0<η) :
    ∀ᶠ n in atTop,meanSum (samplePool v n) (profileTilted (profileTilt a n)) (fun _=>1)/(η*ell n)^2≤1/8 := by
  have H:=sample_tilt_mean_one hm ha hv hv1
  have H' := H.eventually_le_const (show profileCum a v<profileCum a v+1 by linarith only)
  let C:=max (profileCum a v+1) 1
  have hC:0<C:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [H',ell_top.eventually_ge_atTop (8*C/η^2),eventually_ge_atTop (3:ℕ)] with n hmean hLbig hn
  have hL:=ell_pos_of_three_le hn
  have H2 : meanSum (samplePool v n) (profileTilted (profileTilt a n)) (fun _=>1)≤C*ell n :=
    (div_le_iff₀ hL).mp (hmean.trans (le_max_left _ _))
  have H3 : 8*C≤ell n*η^2 := (div_le_iff₀ (sq_pos_of_pos hη)).mp hLbig
  apply (div_le_iff₀ (by positivity : 0<(η*ell n)^2)).mpr
  have H4:=mul_le_mul_of_nonneg_right H3 hL.le
  nlinarith only [H2,H4]

/-- Pick a fixed cutoff fraction below 1 but close enough to make both
truncated profile integrals arbitrarily close to their full values. -/
theorem choose_profile_cutoff {a η:ℝ} (hη:0<η) (_hη1:η≤1/2) :
    ∃ v:ℝ,1-η<v ∧ v<1 ∧ |profileCum a v-profileR a|<η/2 ∧
      |profileFirst a v-profileU a|<η/2 := by
  have H₁ : ContinuousAt (profileCum a) 1 := by unfold profileCum; fun_prop
  have H₂ : ContinuousAt (profileFirst a) 1 := by unfold profileFirst rho; fun_prop
  obtain ⟨δ₁,hδ₁,H₁⟩:=Metric.continuousAt_iff.mp H₁ (η/2) (by positivity)
  obtain ⟨δ₂,hδ₂,H₂⟩:=Metric.continuousAt_iff.mp H₂ (η/2) (by positivity)
  let d:=min (η/2) (min (δ₁/2) (δ₂/2))
  have hd:0<d:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hdη:d≤η/2:=min_le_left _ _
  have hd₁:d≤δ₁/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hd₂:d≤δ₂/2:=(min_le_right _ _).trans (min_le_right _ _)
  let v:=1-d
  have hdist:dist v 1=d:=by rw [Real.dist_eq]; dsimp [v]; rw [show 1-d-1=-d by ring,abs_neg,abs_of_pos hd]
  refine ⟨v,by dsimp [v]; linarith only [hdη,hη],by dsimp [v]; linarith only [hd],?_,?_⟩
  · have H:=H₁ (show dist v 1<δ₁ by rw [hdist]; linarith only [hd₁,hδ₁])
    simpa [Real.dist_eq,profileR] using H
  · have H:=H₂ (show dist v 1<δ₂ by rw [hdist]; linarith only [hd₂,hδ₂])
    simpa [Real.dist_eq,profileFirst_one] using H

theorem profile_harmonic_large (hm:PublishedMertens) {a ε b:ℝ}
    (ha:IsRoot a) (hε:0<ε) (hb:b<profileDelta a) :
    ∀ᶠ n in atTop,b<log (H (ProfileSet a ε) n)/ell n := by
  have hR:=profileR_pos (show 0<a by linarith only [ha.1])
  have hU : 0<profileU a := by
    have H:=profile_moment_relation ha
    by_contra! h
    have J:=mul_nonpos_of_nonneg_of_nonpos (show 0≤a by linarith only [ha.1]) h
    linarith only [H,J,hR]
  let η:=min (1/4) (min (ε/(4*(profileR a+2))) (min (ε/(16*(profileU a+1))) ((profileDelta a-b)/20)))
  have hη:0<η:=lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hη1:η≤1/2:=(min_le_left _ _).trans (by norm_num)
  have hη2:η≤ε/(4*(profileR a+2)):=(min_le_right _ _).trans (min_le_left _ _)
  have hη3:η≤ε/(16*(profileU a+1)):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη4:η≤(profileDelta a-b)/20:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε₁:2*(profileR a+2)*η≤ε:=by
    have H:η*(4*(profileR a+2))≤ε:=(le_div_iff₀ (by positivity)).mp hη2
    nlinarith only [H,hε]
  have hε₂:8*(profileU a+1)*η≤ε:=by
    have H:η*(16*(profileU a+1))≤ε:=(le_div_iff₀ (by positivity)).mp hη3
    nlinarith only [H,hε]
  have hgap:0<profileDelta a-9*η-b:=by linarith only [hη4,hb]
  obtain ⟨v,hv,hv1,hcv,hfv⟩:=choose_profile_cutoff hη hη1
  have hv0:0≤v:=by linarith only [hη1,hv]
  have hm₁:=sample_tilt_mean_one hm ha hv0 hv1.le
  have hm₂:=sample_tilt_mean_moment hm ha hv0 hv1.le
  have H₁ := hm₁.eventually (Metric.ball_mem_nhds _ (show 0<η/2 by positivity))
  have H₂ := hm₂.eventually (Metric.ball_mem_nhds _ (show 0<η/2 by positivity))
  filter_upwards [H₁,H₂,sample_tilt_variance_small hm ha hv0 hv1.le hη,
    sample_tilt_log_size hm ha hv0 hv1,sample_tilt_tail_large hm ha hη hη1 hv hv1.le,
    ell_top.eventually_gt_atTop (log 2/(profileDelta a-9*η-b)),eventually_ge_atTop (3:ℕ)] with n hn1 hn2 hvar hsiz htail hLbig hn
  let P:=samplePool v n
  have hp:∀ p∈P,Nat.Prime p ∧ 3≤p ∧ p≤n:=fun p h=>samplePool_mem hn hv0 hv1.le h
  have hL:=ell_pos_of_three_le hn
  have hn1':|meanSum P (profileTilted (profileTilt a n)) (fun _=>1)/ell n-profileCum a v|<η/2:=by simpa [Metric.mem_ball,Real.dist_eq] using hn1
  have hn2':|meanSum P (profileTilted (profileTilt a n)) (sampleCoordinate n)/ell n-profileFirst a v|<η/2:=by simpa [Metric.mem_ball,Real.dist_eq] using hn2
  have H1 := (abs_sub_le _ (profileCum a v) (profileR a)).trans (add_le_add hn1'.le hcv.le)
  have H2 := (abs_sub_le _ (profileFirst a v) (profileU a)).trans (add_le_add hn2'.le hfv.le)
  have hmean₁ : |meanSum P (profileTilted (profileTilt a n)) (fun _=>1)/ell n-profileR a|≤η := H1.trans (by rw [add_halves])
  have hmean₂ : |meanSum P (profileTilted (profileTilt a n)) (sampleCoordinate n)/ell n-profileU a|≤η := H2.trans (by rw [add_halves])
  have H:=tilted_profile_lower_finite ha hn hη hη1 hε₁ hε₂ P hp hmean₁ hmean₂ hvar hsiz htail
  have Hgap := (div_lt_iff₀ hgap).mp hLbig
  exact (lt_div_iff₀ hL).mpr (by linarith only [H,Hgap])

theorem profile_harmonic_diverges (hm:PublishedMertens) {a ε:ℝ} (ha:IsRoot a) (hε:0<ε) :
    Tendsto (H (ProfileSet a ε)) atTop atTop := by
  have hδ:=profileDelta_pos ha
  let b:=profileDelta a/2
  have hb:0<b:=by dsimp [b]; positivity
  have h:=profile_harmonic_large hm ha hε (show b<profileDelta a by dsimp [b]; linarith only [hδ])
  have Hexp:=Real.tendsto_exp_atTop.comp (ell_top.const_mul_atTop hb)
  apply tendsto_atTop_mono' (f₁:=fun n=>exp (b*ell n)) atTop ?_ Hexp
  filter_upwards [h,eventually_ge_atTop (3:ℕ)] with n hn h3
  have hL:=ell_pos_of_three_le h3
  have H1: b*ell n<log (H (ProfileSet a ε) n):=(lt_div_iff₀ hL).mp hn
  have hH0:=H_nonneg (ProfileSet a ε) n
  have hH:0<H (ProfileSet a ε) n:=by
    by_contra! hh
    have H2 : H (ProfileSet a ε) n=0:=le_antisymm hh hH0
    rw [H2,Real.log_zero] at H1
    exact (not_lt_of_ge (mul_nonneg hb.le hL.le)) H1
  exact (Real.exp_le_exp.mpr H1.le).trans_eq (Real.exp_log hH)

theorem profile_harmonic_lower (hm:PublishedMertens) {a:ℝ} (ha:IsRoot a)
    {ε c:ℝ} (hε:0<ε) (hc:c<profileDelta a) :
    ∀ᶠ n in atTop,c*ell n≤log (H (ProfileSet a ε) n) := by
  filter_upwards [profile_harmonic_large hm ha hε hc,eventually_ge_atTop (3:ℕ)] with n hn h3
  exact ((lt_div_iff₀ (ell_pos_of_three_le h3)).mp hn).le

#print axioms profile_harmonic_lower
#print axioms profile_harmonic_large
#print axioms profile_harmonic_diverges
end ErdosSarkozySharp
