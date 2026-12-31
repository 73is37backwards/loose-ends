module
public import problems.erdos_sarkozy_divisor_constant.lean.PointMoments
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Topology

theorem quarter_good_mass {P:Finset ℕ} {n:ℕ} {M η:ℝ} (hn:3≤n) (hM:0<M) (hη:0<η)
    (hp:∀p∈P,p.Prime)
    (hmean:|meanSum P (profileTilted (quarterTilt M n)) (fun p=>ell n-ell p) - M^2|≤η/2*M^2)
    (hvar:(∑p∈P,(ell n-ell p)^2*profileTilted (quarterTilt M n) p)/(η/2*M^2)^2≤1/4)
    (hsize:meanSum P (profileTilted (quarterTilt M n)) (fun p=>log (p:ℝ))/log n≤1/4) :
    (1/2:ℝ)≤eventMass P (profileTilted (quarterTilt M n)) (quarterGood n M η) := by
  let w:=profileTilted (quarterTilt M n)
  let c:=fun p:ℕ=>ell n-ell p
  let G:=fun U:Finset ℕ=>η/2*M^2≤|quarterScore n U-meanSum P w c|
  let F:=fun U:Finset ℕ=>log n≤∑p∈U,log (p:ℝ)
  have hw:=profileTilted_bounds (P:=P) (r:=quarterTilt M n) (fun p h=>(hp p h).pos) (fun p h=>exp_pos _)
  have hG:eventMass P w G≤1/4:=(eventMass_chebyshev P w c hw (by positivity : 0<η/2*M^2)).trans hvar
  have hlog:0<log (n:ℝ):=log_pos (by exact_mod_cast (show 1<n by omega))
  have hF:eventMass P w F≤1/4:=by
    have H:=eventMass_markov P w (fun U=>∑p∈U,log (p:ℝ)) hw
      (fun U hU=>sum_nonneg (fun p hp'=>log_nonneg (by exact_mod_cast (hp p (hU hp')).pos))) hlog
    rw [expectation_selected_sum] at H
    exact H.trans hsize
  have hbad:eventMass P w (fun U=>¬quarterGood n M η U)≤eventMass P w (fun U=>G U∨F U):=by
    apply eventMass_mono P w hw
    intro U hU hbad
    by_contra! h
    have hscore : |quarterScore n U-M^2|≤η*M^2:=by
      have H: |quarterScore n U-meanSum P w c|≤η/2*M^2:=le_of_lt (lt_of_not_ge h.1)
      have J: |quarterScore n U-M^2|≤η/2*M^2+η/2*M^2:=(abs_sub_le _ (meanSum P w c) _).trans (add_le_add H hmean)
      linarith only [J]
    have hbnd:=abs_le.mp hscore
    exact hbad ⟨sample_product_bound (fun p h=>(hp p (hU h))) (by omega) (lt_of_not_ge h.2),by linarith only [hbnd.1],by linarith only [hbnd.2]⟩
  have H:=hbad.trans (eventMass_union_le P w G F hw)
  have J:=eventMass_compl P w (quarterGood n M η)
  linarith only [H,J,hG,hF]

theorem quarter_variance_small (hm:PublishedMertens) {κ α β η:ℝ} (hκ:0<κ) (hα:0<α) (hab:α≤β) (hη:0<η) :
    ∀ᶠ n in atTop,(∑p∈quarterPool κ α β n,(ell n-ell p)^2*quarterW κ n p)/(η/2*(quarterM κ n)^2)^2≤1/4 := by
  have H:=quarter_tilt_count hm hκ hα hab
  have hI:quarterIntegral0 α β<2:=by unfold quarterIntegral0; linarith only [exp_le_one_iff.mpr (neg_nonpos.mpr hα.le),exp_pos (-β)]
  filter_upwards [H.eventually_le_const hI,quarterPool_bounds hκ hα hab,(quarterM_top hκ).eventually_ge_atTop (32*β^2/η^2)] with n hc hb hMbig
  obtain ⟨hM,hP⟩:=hb
  let P:=quarterPool κ α β n
  let M:=quarterM κ n
  let w:=quarterW κ n
  have hw:=profileTilted_bounds (P:=P) (r:=quarterTilt M n) (fun p hp=>(hP p hp).1.pos) (fun p hp=>exp_pos _)
  have hc' : (∑p∈P,w p)≤2*M:=by
    have J:meanSum P w (fun _=>1)≤2*M:=(div_le_iff₀ hM).mp hc
    simpa [meanSum] using J
  have hβ:0<β:=hα.trans_le hab
  have Hsum : (∑p∈P,(ell n-ell p)^2*w p)≤(β*M)^2*(2*M) := by
    calc
      _≤ ∑p∈P,(β*M)^2*w p := sum_le_sum (fun p hp=>mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ((mul_nonneg hα.le hM.le).trans (hP p hp).2.2.2.1) (hP p hp).2.2.2.2 2) (hw p hp).1)
      _=(β*M)^2*(∑p∈P,w p):=by rw [mul_sum]
      _≤_:=mul_le_mul_of_nonneg_left hc' (sq_nonneg _)
  have hbig:32*β^2≤M*η^2:=(div_le_iff₀ (sq_pos_of_pos hη)).mp hMbig
  apply (div_le_iff₀ (by positivity : 0<(η/2*M^2)^2)).mpr
  have J:=mul_le_mul_of_nonneg_right hbig (by positivity : 0≤M^3)
  nlinarith only [Hsum,J]

theorem quarter_size_small (hm:PublishedMertens) {κ α β:ℝ} (hκ:0<κ) (hα:0<α) (hab:α≤β) :
    ∀ᶠ n in atTop,meanSum (quarterPool κ α β n) (quarterW κ n) (fun p=>log (p:ℝ))/log n≤1/4 := by
  have H:=quarter_tilt_count hm hκ hα hab
  have hI:quarterIntegral0 α β<2:=by unfold quarterIntegral0; linarith only [exp_le_one_iff.mpr (neg_nonpos.mpr hα.le),exp_pos (-β)]
  have hlim:Tendsto (fun n=>exp (-(α*quarterM κ n))* (2*quarterM κ n)) atTop (𝓝 0):=by
    have J:=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ((quarterM_top hκ).const_mul_atTop hα)
    have K:=J.const_mul (2/α)
    rw [mul_zero] at K
    apply K.congr
    intro n
    simp only [Function.comp_apply,pow_one]
    field_simp [hα.ne']
  filter_upwards [H.eventually_le_const hI,quarterPool_bounds hκ hα hab,hlim.eventually_le_const (by norm_num : (0:ℝ)<1/4),eventually_ge_atTop (3:ℕ)] with n hc hb hsmall h3
  obtain ⟨hM,hP⟩:=hb
  let P:=quarterPool κ α β n
  let M:=quarterM κ n
  let w:=quarterW κ n
  have hw:=profileTilted_bounds (P:=P) (r:=quarterTilt M n) (fun p hp=>(hP p hp).1.pos) (fun p hp=>exp_pos _)
  have hc' : (∑p∈P,w p)≤2*M:=by
    have J:meanSum P w (fun _=>1)≤2*M:=(div_le_iff₀ hM).mp hc
    simpa [meanSum] using J
  have hlog:0<log (n:ℝ):=log_pos (by exact_mod_cast (show 1<n by omega))
  change (∑p∈P,log (p:ℝ)*w p)/log n≤_
  rw [sum_div]
  calc
    _≤∑p∈P,exp (-(α*M))*w p:=by
      apply sum_le_sum
      intro p hp
      have hlp:0<log (p:ℝ):=log_pos (by exact_mod_cast (show 1<p from (hP p hp).1.one_lt))
      have he:log (p:ℝ)/log n=exp (-(ell n-ell p)):=by
        rw [←Real.exp_log hlp,←Real.exp_log hlog,←Real.exp_sub]
        unfold ell
        congr 1
        ring
      rw [mul_comm (log (p:ℝ)),mul_div_assoc,he,mul_comm]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg (hP p hp).2.2.2.1)) (hw p hp).1
    _=exp (-(α*M))*(∑p∈P,w p):=by rw [mul_sum]
    _≤exp (-(α*M))*(2*M):=mul_le_mul_of_nonneg_left hc' (exp_nonneg _)
    _≤_:=hsmall

theorem quarter_choose_window {η:ℝ} (hη:0<η) (_hη1:η<1) :
    ∃ α β:ℝ,0<α ∧ α<β ∧ |quarterIntegral0 α β-1|<η/4 ∧ |quarterIntegral1 α β-1|<η/4 := by
  let α:=η/16
  have hα:0<α:=by dsimp [α]; positivity
  have hαs:α<η/8:=by dsimp [α]; linarith only [hη]
  have h0:1-α≤exp (-α):=by linarith only [add_one_le_exp (-α)]
  have h1:exp (-α)≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr hα.le)
  have h2:exp (-α)≤(α+1)*exp (-α):=by nlinarith only [mul_nonneg hα.le (exp_nonneg (-α))]
  have h3:(α+1)*exp (-α)≤1:=by
    have H:=add_one_le_exp α
    rw [exp_neg]
    exact (mul_le_mul_of_nonneg_right H (inv_nonneg.mpr (exp_nonneg α))).trans_eq (mul_inv_cancel₀ (exp_ne_zero _))
  have HB: Tendsto (fun b:ℝ=>(b+1)*exp (-b)) atTop (𝓝 0):=by
    have H:=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    have J:=Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have K:=H.add J
    rw [add_zero] at K
    apply K.congr
    intro b
    simp only [Function.comp_apply,pow_one]
    ring
  have Hβ : ∀ᶠ β:ℝ in atTop,α<β ∧ (β+1)*exp (-β)<η/8 := (eventually_gt_atTop α).and (HB.eventually (gt_mem_nhds (by positivity : (0:ℝ)<η/8)))
  obtain ⟨β,hβ,hβs⟩:=Hβ.exists
  have hβ0:0<β:=hα.trans hβ
  have hβe:exp (-β)≤(β+1)*exp (-β):=by nlinarith only [mul_nonneg hβ0.le (exp_nonneg (-β))]
  refine ⟨α,β,hα,hβ,?_,?_⟩
  · unfold quarterIntegral0
    exact abs_lt.mpr ⟨by linarith only [h0,hαs,hβe,hβs],by linarith only [h1,exp_pos (-β),hη]⟩
  · unfold quarterIntegral1
    exact abs_lt.mpr ⟨by linarith only [h0,h2,hαs,hβs],by linarith only [h3,mul_pos (show 0<β+1 by linarith only [hβ0]) (exp_pos (-β)),hη]⟩

theorem quarter_sampling_eventual (hm:PublishedMertens) :
    ∀ κ>0,∀ η>0,η<1→∀ B>0, ∀ᶠ n in atTop,∃ P:Finset ℕ,
      let M:=κ*sqrt (ell n)
      (∀p∈P,Nat.Prime p) ∧ (∀p∈P,B≤ell n-ell p) ∧
      1-η≤log (normalizer P (quarterTilt M n))/M ∧
      log (normalizer P (quarterTilt M n))/M≤1+η ∧
      (1/2:ℝ)≤eventMass P (profileTilted (quarterTilt M n)) (quarterGood n M η) := by
  intro κ hκ η hη hη1 B hB
  obtain ⟨α,β,hα,hab,hI0,hI1⟩:=quarter_choose_window hη hη1
  have H0:=quarter_normalizer_tendsto hm hκ hα hab.le
  have H1:=quarter_tilt_moment hm hκ hα hab.le
  have J0:=H0.eventually (Metric.ball_mem_nhds _ (show 0<η/4 by positivity))
  have J1:=H1.eventually (Metric.ball_mem_nhds _ (show 0<η/4 by positivity))
  filter_upwards [J0,J1,quarterPool_bounds hκ hα hab.le,(quarterM_top hκ).eventually_ge_atTop (B/α),quarter_variance_small hm hκ hα hab.le hη,
    quarter_size_small hm hκ hα hab.le,eventually_ge_atTop (3:ℕ)] with n hn0 hn1 hnP hnB hvar hsize h3
  obtain ⟨hM,hP⟩:=hnP
  let P:=quarterPool κ α β n
  let M:=quarterM κ n
  let w:=quarterW κ n
  refine ⟨P,fun p hp=>(hP p hp).1,fun p hp=>?_,?_,?_,?_⟩
  · exact (show B≤α*M by have H: B≤M*α:=(div_le_iff₀ hα).mp hnB; simpa [mul_comm] using H).trans (hP p hp).2.2.2.1
  · have H0':|log (normalizer P (quarterTilt M n))/M-quarterIntegral0 α β|<η/4:=by simpa [Metric.mem_ball,Real.dist_eq] using hn0
    have J:|log (normalizer P (quarterTilt M n))/M-1|≤η/2:= (abs_sub_le _ (quarterIntegral0 α β) 1).trans (by linarith only [H0',hI0])
    change 1-η≤log (normalizer P (quarterTilt M n))/M
    linarith only [(abs_le.mp J).1,hη]
  · have H0':|log (normalizer P (quarterTilt M n))/M-quarterIntegral0 α β|<η/4:=by simpa [Metric.mem_ball,Real.dist_eq] using hn0
    have J:|log (normalizer P (quarterTilt M n))/M-1|≤η/2:= (abs_sub_le _ (quarterIntegral0 α β) 1).trans (by linarith only [H0',hI0])
    change log (normalizer P (quarterTilt M n))/M≤1+η
    linarith only [(abs_le.mp J).2,hη]
  · apply quarter_good_mass h3 hM hη (fun p hp=>(hP p hp).1) _ hvar hsize
    have H1':|meanSum P w (fun p=>ell n-ell p)/M^2-quarterIntegral1 α β|<η/4:=by simpa [Metric.mem_ball,Real.dist_eq] using hn1
    have J:|meanSum P w (fun p=>ell n-ell p)/M^2-1|≤η/2:=(abs_sub_le _ (quarterIntegral1 α β) 1).trans (by linarith only [H1',hI1])
    have he: |meanSum P w (fun p=>ell n-ell p)/M^2-1|=|meanSum P w (fun p=>ell n-ell p)-M^2|/M^2:=by
      rw [show meanSum P w (fun p=>ell n-ell p)/M^2-1=(meanSum P w (fun p=>ell n-ell p)-M^2)/M^2 by rw [sub_div,div_self (sq_pos_of_pos hM).ne'],abs_div,abs_of_pos (sq_pos_of_pos hM)]
    rw [he] at J
    exact (div_le_iff₀ (sq_pos_of_pos hM)).mp J

#print axioms quarter_sampling_eventual
end ErdosSarkozySharp
