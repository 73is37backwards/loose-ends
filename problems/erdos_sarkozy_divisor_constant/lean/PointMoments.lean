module
public import problems.erdos_sarkozy_divisor_constant.lean.PointWindow
public import problems.erdos_sarkozy_divisor_constant.lean.QuarterFamily
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real MeasureTheory intervalIntegral
open scoped BigOperators Topology Interval

noncomputable def quarterM (κ:ℝ) (n:ℕ) : ℝ := κ*sqrt (ell n)
noncomputable def quarterPool (κ α β:ℝ) (n:ℕ) := quarterWindow (ell n) (quarterM κ n) α β
noncomputable def quarterW (κ:ℝ) (n p:ℕ) := profileTilted (quarterTilt (quarterM κ n) n) p
noncomputable def quarterIntegral0 (α β:ℝ) := exp (-α)-exp (-β)
noncomputable def quarterIntegral1 (α β:ℝ) := (α+1)*exp (-α)-(β+1)*exp (-β)

theorem quarterM_top {κ:ℝ} (hκ:0<κ) : Tendsto (quarterM κ) atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp ell_top).const_mul_atTop hκ

theorem quarterM_window {κ β:ℝ} (_hκ:0<κ) : ∀ᶠ n in atTop,0≤ell n-β*quarterM κ n := by
  have H:=Real.tendsto_sqrt_atTop.comp ell_top
  filter_upwards [H.eventually_ge_atTop (β*κ),eventually_ge_atTop (3:ℕ)] with n hn h3
  have hL:=ell_pos_of_three_le h3
  have hn':β*κ≤sqrt (ell n):=hn
  have J:=mul_nonneg (sub_nonneg.mpr hn') (sqrt_nonneg (ell n))
  unfold quarterM
  nlinarith only [J,Real.sq_sqrt hL.le]

theorem quarterPool_bounds {κ α β:ℝ} (hκ:0<κ) (hα:0<α) (hab:α≤β) :
    ∀ᶠ n in atTop,0<quarterM κ n ∧ (∀p∈quarterPool κ α β n,
       p.Prime ∧ 3≤p ∧ p≤n ∧ α*quarterM κ n≤ell n-ell p ∧ ell n-ell p≤β*quarterM κ n) := by
  filter_upwards [(quarterM_top hκ).eventually_gt_atTop 0,quarterM_window (β:=β) hκ,eventually_ge_atTop (3:ℕ)] with n hM hL h3
  refine ⟨hM,?_⟩
  intro p hp
  obtain ⟨hp',hp3,hlo,hhi⟩:=(quarterWindow_mem hM hab hL).mp hp
  refine ⟨hp',hp3,?_,hlo,hhi⟩
  by_contra! h
  have H:=ell_strictMono (by omega : 2≤n) h
  linarith only [H,hlo,mul_pos hα hM]

theorem quarter_raw_count (hm:PublishedMertens) {κ α β:ℝ} (hκ:0<κ) (hα:0<α) (hab:α≤β) :
    Tendsto (fun n=>(∑ p∈quarterPool κ α β n,quarterTilt (quarterM κ n) n p/p)/quarterM κ n) atTop (𝓝 (quarterIntegral0 α β)) := by
  let f:=fun u:ℝ=>exp (-(u+α))
  let f':=fun u:ℝ=> -exp (-(u+α))
  let F:=fun u:ℝ=> -exp (-(u+α))
  have hf (u:ℝ) : HasDerivAt f (f' u) u := by
    convert (((hasDerivAt_id u).add_const α).neg.exp) using 1
    · rfl
    · change -exp (-(u+α))=exp (-(u+α))*(-1)
      ring
  have hF (u:ℝ) : HasDerivAt F (f u) u := by
    convert (hf u).neg using 1
    change exp (-(u+α)) = -(-exp (-(u+α)))
    ring
  have hfc:Continuous f':=by dsimp [f']; fun_prop
  have hb (u:ℝ) (hu:u∈Set.Icc (0:ℝ) (β-α)) : |f' u|≤1 := by
    simp only [f',abs_neg,abs_of_pos (exp_pos _),exp_le_one_iff]
    linarith only [hu.1,hα]
  have H:=quarterWindow_weighted_tendsto hm hab hf hfc hF (by norm_num : (0:ℝ)≤1) hb
    (L:=ell) (M:=quarterM κ) (quarterM_top hκ) (quarterM_window (β:=β) hκ)
  have heq:F (β-α)-F 0=quarterIntegral0 α β:=by unfold F quarterIntegral0; rw [show β-α+α=β by ring,zero_add]; ring
  rw [heq] at H
  apply H.congr'
  filter_upwards [(quarterM_top hκ).eventually_gt_atTop 0] with n hM
  congr 1
  apply sum_congr rfl
  intro p hp
  have J: -(quarterCoord (ell n) (quarterM κ n) α p+α)=-(ell n-ell p)/quarterM κ n:=by unfold quarterCoord; ring
  unfold f quarterTilt
  rw [J]
  ring

theorem quarter_raw_moment (hm:PublishedMertens) {κ α β:ℝ} (hκ:0<κ) (hα:0<α) (hab:α≤β) :
    Tendsto (fun n=>(∑ p∈quarterPool κ α β n,((ell n-ell p)/quarterM κ n)*quarterTilt (quarterM κ n) n p/p)/quarterM κ n)
      atTop (𝓝 (quarterIntegral1 α β)) := by
  let f:=fun u:ℝ=>(u+α)*exp (-(u+α))
  let f':=fun u:ℝ=>(1-(u+α))*exp (-(u+α))
  let F:=fun u:ℝ=> -(u+α+1)*exp (-(u+α))
  have hf (u:ℝ) : HasDerivAt f (f' u) u := by
    convert (((hasDerivAt_id u).add_const α).mul (((hasDerivAt_id u).add_const α).neg.exp)) using 1
    · rfl
    · change (1-(u+α))*exp (-(u+α))=1*exp (-(u+α))+(u+α)*(exp (-(u+α))*(-1))
      ring
  have hF (u:ℝ) : HasDerivAt F (f u) u := by
    convert ((((hasDerivAt_id u).add_const α).add_const 1).neg.mul (((hasDerivAt_id u).add_const α).neg.exp)) using 1
    · rfl
    · change (u+α)*exp (-(u+α))=(-1)*exp (-(u+α))+(-(u+α+1))*(exp (-(u+α))*(-1))
      ring
  have hfc:Continuous f':=by dsimp [f']; fun_prop
  have hb (u:ℝ) (hu:u∈Set.Icc (0:ℝ) (β-α)) : |f' u|≤β+1 := by
    have H:0≤u+α:=by linarith only [hu.1,hα]
    have J: u+α≤β:=by linarith only [hu.2]
    have K:exp (-(u+α))≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr H)
    unfold f'
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) K).trans (abs_le.mpr ⟨by linarith only [J],by linarith only [H,J]⟩)
  have H:=quarterWindow_weighted_tendsto hm hab hf hfc hF (show 0≤β+1 by linarith only [hab,hα]) hb
    (L:=ell) (M:=quarterM κ) (quarterM_top hκ) (quarterM_window (β:=β) hκ)
  have heq:F (β-α)-F 0=quarterIntegral1 α β:=by unfold F quarterIntegral1; rw [show β-α+α=β by ring,zero_add]; ring
  rw [heq] at H
  apply H.congr'
  filter_upwards [(quarterM_top hκ).eventually_gt_atTop 0] with n hM
  congr 1
  apply sum_congr rfl
  intro p hp
  have J: quarterCoord (ell n) (quarterM κ n) α p+α=(ell n-ell p)/quarterM κ n:=by unfold quarterCoord; ring
  unfold f quarterTilt
  rw [J,neg_div]
  ring

theorem quarterTilt_range {κ α:ℝ} {n p:ℕ} (hα:0<α) (hM:0<quarterM κ n)
    (hp:α*quarterM κ n≤ell n-ell p) : 0<quarterTilt (quarterM κ n) n p ∧ quarterTilt (quarterM κ n) n p≤1 := by
  unfold quarterTilt
  refine ⟨exp_pos _,exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ?_) hM.le)⟩
  exact (mul_pos hα hM).le.trans hp

theorem quarter_tilt_count (hm:PublishedMertens) {κ α β:ℝ} (hκ:0<κ) (hα:0<α) (hab:α≤β) :
    Tendsto (fun n=>meanSum (quarterPool κ α β n) (quarterW κ n) (fun _=>1)/quarterM κ n)
      atTop (𝓝 (quarterIntegral0 α β)) := by
  obtain ⟨C,hC,herr⟩:=tilt_mean_error_uniform
  have H:=quarter_raw_count hm hκ hα hab
  have hC0:Tendsto (fun n=>C/quarterM κ n) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (quarterM_top hκ)
  have hlo:=H.sub hC0
  simp only [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo H
  all_goals
    filter_upwards [quarterPool_bounds hκ hα hab] with n hn
    obtain ⟨hM,hP⟩:=hn
    have J:=herr (quarterPool κ α β n) (quarterTilt (quarterM κ n) n) (fun _=>1)
      (fun p hp=>(hP p hp).1.pos) (fun p hp=>quarterTilt_range hα hM (hP p hp).2.2.2.1) (by simp)
    simp only [one_mul] at J
    unfold quarterW
  · rw [←sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [J.2]) hM.le
  · exact div_le_div_of_nonneg_right (by linarith only [J.1]) hM.le

theorem quarter_tilt_moment (hm:PublishedMertens) {κ α β:ℝ} (hκ:0<κ) (hα:0<α) (hab:α≤β) :
    Tendsto (fun n=>meanSum (quarterPool κ α β n) (quarterW κ n) (fun p=>ell n-ell p)/(quarterM κ n)^2)
      atTop (𝓝 (quarterIntegral1 α β)) := by
  have hβ:0<β:=hα.trans_le hab
  obtain ⟨C,hC,herr⟩:=tilt_mean_error_uniform
  have H:=quarter_raw_moment hm hκ hα hab
  have hC0:Tendsto (fun n=>β*C/quarterM κ n) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (quarterM_top hκ)
  have hlo:=H.sub hC0
  simp only [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo H
  all_goals
    filter_upwards [quarterPool_bounds hκ hα hab] with n hn
    obtain ⟨hM,hP⟩:=hn
    let P:=quarterPool κ α β n
    let r:=quarterTilt (quarterM κ n) n
    let c:=fun p:ℕ=>(ell n-ell p)/quarterM κ n
    have hc (p:ℕ) (hp:p∈P) : 0≤c p ∧ c p≤β:=by
      exact ⟨div_nonneg ((mul_nonneg hα.le hM.le).trans (hP p hp).2.2.2.1) hM.le,(div_le_iff₀ hM).mpr (hP p hp).2.2.2.2⟩
    have J:=herr P r (fun p=>c p/β) (fun p hp=>(hP p hp).1.pos)
      (fun p hp=>quarterTilt_range hα hM (hP p hp).2.2.2.1)
      (fun p hp=>⟨div_nonneg (hc p hp).1 hβ.le,(div_le_one hβ).mpr (hc p hp).2⟩)
    have he1:(∑ p∈P,c p/β*r p/p)=(∑p∈P,c p*r p/p)/β:=by
      rw [sum_div]
      apply sum_congr rfl
      intro p hp
      ring
    have he2:meanSum P (profileTilted r) (fun p=>c p/β)=meanSum P (profileTilted r) (fun p=>ell n-ell p)/(quarterM κ n*β):=by
      unfold meanSum
      rw [sum_div]
      apply sum_congr rfl
      intro p hp
      unfold c
      ring
    rw [he1,he2] at J
    have he3: (∑ p∈P,c p*r p/p)/β-meanSum P (profileTilted r) (fun p=>ell n-ell p)/(quarterM κ n*β)=
        ((∑ p∈P,c p*r p/p)-meanSum P (profileTilted r) (fun p=>ell n-ell p)/quarterM κ n)/β:=by rw [sub_div,div_div]
    rw [he3] at J
    have J1 := (le_div_iff₀ hβ).mp J.1
    rw [zero_mul] at J1
    have J2 := (div_le_iff₀ hβ).mp J.2
    have he4:meanSum P (profileTilted r) (fun p=>ell n-ell p)/(quarterM κ n)^2 =
        (meanSum P (profileTilted r) (fun p=>ell n-ell p)/quarterM κ n)/quarterM κ n:=by rw [div_div,pow_two]
  · change (∑p∈P,c p*r p/p)/quarterM κ n-β*C/quarterM κ n≤meanSum P (profileTilted r) (fun p=>ell n-ell p)/(quarterM κ n)^2
    rw [←sub_div,he4]
    exact div_le_div_of_nonneg_right (by linarith only [J2]) hM.le
  · change meanSum P (profileTilted r) (fun p=>ell n-ell p)/(quarterM κ n)^2≤(∑p∈P,c p*r p/p)/quarterM κ n
    rw [he4]
    exact div_le_div_of_nonneg_right (by linarith only [J1]) hM.le

theorem quarter_normalizer_tendsto (hm:PublishedMertens) {κ α β:ℝ} (hκ:0<κ) (hα:0<α) (hab:α≤β) :
    Tendsto (fun n=>log (normalizer (quarterPool κ α β n) (quarterTilt (quarterM κ n) n))/quarterM κ n)
      atTop (𝓝 (quarterIntegral0 α β)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (quarter_tilt_count hm hκ hα hab) (quarter_raw_count hm hκ hα hab)
  all_goals
    filter_upwards [quarterPool_bounds hκ hα hab] with n hn
    obtain ⟨hM,hP⟩:=hn
    let P:=quarterPool κ α β n
    let r:=quarterTilt (quarterM κ n) n
    have hr:∀p∈P,0<r p:=fun p hp=>exp_pos _
  · apply div_le_div_of_nonneg_right _ hM.le
    simpa [meanSum,quarterW,P,r] using (log_normalizer_ge (P:=P) (r:=r) (fun p hp=>(hP p hp).1.pos) hr)
  · apply div_le_div_of_nonneg_right _ hM.le
    change log (normalizer P r)≤∑p∈P,r p/p
    rw [normalizer,Real.log_prod (fun p hp=>ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hr p hp).le (by exact_mod_cast (hP p hp).1.pos.le))))]
    apply sum_le_sum
    intro p hp
    have J:=Real.log_le_sub_one_of_pos (show 0<(1:ℝ)+r p/(p:ℝ) from add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hr p hp).le (by exact_mod_cast (hP p hp).1.pos.le)))
    linarith only [J]

#print axioms quarter_tilt_moment
#print axioms quarter_normalizer_tendsto
end ErdosSarkozySharp
