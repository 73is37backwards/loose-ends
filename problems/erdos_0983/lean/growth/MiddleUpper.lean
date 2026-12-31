module
public import problems.erdos_0983.lean.growth.MiddleUpperFinite
public import problems.erdos_0983.lean.growth.MiddleNumeric
public import problems.erdos_0983.lean.growth.MiddleCutoff
public import problems.erdos_0983.lean.growth.MiddleCost
public import problems.erdos_0983.lean.growth.MiddleRadiusBridge
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real Finset
open scoped Topology BigOperators

theorem middle_open_upper (hmert:Param.PublishedTwoSidedMertens)
    {a:ℝ} (ha:1/3<a) (ha1:a<1/2) (k:ℕ→ℕ)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hta:Tendsto (fun n=>log ((k n-n.primeCounting:ℕ):ℝ)/X n) atTop (𝓝 a))
    {z:ℝ} (hz:max (2/3-a) (5/4-9*a/4)<z) :
    ∀ᶠ n in atTop,log (f (k n) n:ℝ)/X n<z := by
  let t:=fun n=>k n-n.primeCounting
  have ht0 : ∀ᶠ n in atTop,0<t n := hk.mono (fun n hn=>Nat.sub_pos_of_lt hn.1)
  have heq : ∀ᶠ n in atTop,n.primeCounting+t n=k n := hk.mono (fun n hn=>by dsimp [t]; omega)
  have hp : 0<max (2/3-a) (5/4-9*a/4) := by exact lt_of_lt_of_le (by linarith : 0<2/3-a) (le_max_left _ _)
  have hlt : max (2/3-a) (5/4-9*a/4)<1 := by exact max_lt (by linarith) (by linarith)
  let c:ℝ := (max (2/3-a) (5/4-9*a/4)+min z 1)/2
  have hc : max (2/3-a) (5/4-9*a/4)<c := by dsimp [c]; have := lt_min hz hlt; linarith
  have hcz : c<z := by dsimp [c]; linarith [min_le_left z (1:ℝ)]
  have hc1 : c<1 := by dsimp [c]; linarith [min_le_right z (1:ℝ)]
  have hc0 : 0<c := hp.trans hc
  obtain ⟨η,b,β0,β1,γ,hη,hb,hbA,hba,hβ0,hβ0a,hβ0B,hβ0c,
    hβ1,hβ1a,hβ1B,hβ1cut,hγcut,hγc⟩ := middle_parameters ha ha1 hc
  have hb0 : 0<b := by linarith
  have hb1 : b<1 := by linarith
  have hγ : 0<γ := by linarith
  obtain ⟨l,hl⟩ := exists_nat_gt (1/η)
  have hl' : 1<η*(l:ℝ) := by
    have H := (div_lt_iff₀ hη).mp hl
    simpa [mul_comm] using H
  obtain ⟨_,hmL⟩ := poly_m_scale (show 0<a by linarith) hta
  obtain ⟨_,hBL⟩ := poly_power_floor_scale hb0
  obtain ⟨_,hDL⟩ := poly_power_floor_scale hη
  obtain ⟨hK0,hK0L⟩ := poly_K_scale hβ0
  obtain ⟨hK1,hK1L⟩ := poly_K_scale hβ1
  obtain ⟨hr,hrL⟩ := poly_power_floor_scale hc0
  change (∀ᶠ n in atTop,2≤polyY c n) at hr
  change Tendsto (fun n=>log (polyY c n:ℝ)/X n) atTop (𝓝 c) at hrL
  have hBscale : Tendsto (fun n=>log (polyB b n:ℝ)/X n) atTop (𝓝 b) := hBL
  have hDscale : Tendsto (fun n=>log (polyGraphD η n:ℝ)/X n) atTop (𝓝 η) := hDL
  have hr0 : ∀ᶠ n in atTop,0<polyY c n := hr.mono (fun _ H=>by omega)
  have hrπ : ∀ᶠ n in atTop,polyY c n≤n.primeCounting :=
    (padding_numeric_eventual hmert hc0 hc1 hrL hr0).mono (fun n H=>H.2.2.1)
  have hrow0 := middle_row_numeric_eventual (l:=l) (show 0<a by linarith) hb0 hb1 hβ0 hη
    (by linarith : β0<b) hba hl' hta
  have hrow1 := middle_row_numeric_eventual (l:=l) (show 0<a by linarith) hb0 hb1 hβ1 hη
    (by linarith : β1<b) hba hl' hta
  have hcell := middle_cell_count_eventual (show 0<a by linarith) ht0 hta
  have hcut := middle_cutoff_eventual hb hβ1 hγ hβ1cut hγcut 8
  have hcost := middle_cost_eventual (l:=l) hβ0 hβ1 hγ hβ0c hγc
  have hmarg0 := middle_zero_margin_eventual ha1.le hη hβ0a hmL hK0L hDscale
  have hmarg1 := middle_union_margin_eventual ha.le ha1.le hη hbA hβ1a hmL hBscale hK1L hDscale
  have hmarg3 := middle_triple_margin_eventual hη hbA hβ1a hmL hBscale hK1L hDscale
  have hBound : ∀ᶠ n in atTop,∀ A:Finset ℕ,A⊆Icc 1 n→A.card=k n→BoundedWitness A (polyY c n) := by
    filter_upwards [hrow0,hrow1,hcell,hcut,hcost,heq,hrπ,hK0,hK1,
      poly_weight_cap_eventual hβ0 hmert,poly_weight_cap_eventual hβ1 hmert,
      hmarg0,hmarg1,hmarg3,(poly_y_top hγ).eventually_ge_atTop 4,eventually_gt_atTop (0:ℕ)]
      with n hrow0 hrow1 hcell hcut hcost heq hrπ hK0 hK1 hwt0 hwt1 hmarg0 hmarg1 hmarg3 hL hn
    dsimp only at hrow0 hrow1 hcut
    obtain ⟨hy0,hB,hBn,hYB0,hm,hD,hmP,hpaths,hDirect0,hcap0,hyM0,hR0⟩ := hrow0
    obtain ⟨hy1,_,_,hYB,_,_,_,_,hDirect1,hcap1,hyM1,hR1⟩ := hrow1
    obtain ⟨hpow,hpowY,hcut⟩ := hcut
    have hY : n/(polyB b n)^2≤polyY β1 n := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by simpa [Nat.mul_comm] using hpowY) |>.le
    have hhi : (2*(polyY γ n+1)+1)*(2*(2*polyR β1 l n+2))≤polyY c n := by
      convert hcost.2 using 1; ring
    exact middle_upper_finite (B:=polyB b n) (t:=t n) (L:=polyY γ n) (u:=middleU n)
      (K0:=sampleK n (polyY β0 n)) (K1:=sampleK n (polyY β1 n))
      hn hB hBn hpow hY hYB heq.le hcost.1 hhi hrπ (by unfold middleU; omega) hm hD hcell hL hcut
      hy0 hy1 hcap0 hcap1 (by linarith [hK0.1]) (by linarith [hK1.1]) hK0.2 hK1.2 hwt0 hwt1 hmP hpaths
      hDirect0 hDirect1 (by rfl) (by rfl) hyM0 hyM1 hR0 hR1 hmarg0 hmarg3 hmarg1
  have hf := f_le_of_bounded_eventual hmert hc0 hc1 hrL hr0 (hk.mono (fun _ H=>H.1.le)) hBound
  filter_upwards [hf,hr0,hrL.eventually_lt_const hcz,X_tendsto.eventually_gt_atTop 0] with n hf hr hz hx
  by_cases h0:f (k n) n=0
  · simp [h0]; linarith
  · have hfpos:(0:ℝ)<f (k n) n := by exact_mod_cast Nat.pos_of_ne_zero h0
    have H : (f (k n) n:ℝ)≤polyY c n := by exact_mod_cast hf
    exact (div_le_div_of_nonneg_right (Real.log_le_log hfpos H) hx.le).trans_lt hz

#print axioms middle_open_upper
end Erdos983Intermediate.Growth
