module
public import problems.erdos_0983.lean.phase.Main
public import problems.erdos_0983.lean.phase.Power
public import problems.erdos_0983.lean.phase.InverseRateLarge
public import problems.erdos_0983.lean.Asymptotic
@[expose] public section

namespace Erdos983Intermediate.Phase
open Filter Real
open scoped Topology

noncomputable def canonicalT (n : ℕ) : ℕ := ⌊(n:ℝ)*exp (-(L n)^2)⌋₊
noncomputable def canonicalK (n : ℕ) : ℕ := n.primeCounting+canonicalT n

theorem canonical_raw_top : Tendsto (fun n : ℕ => (n:ℝ)*exp (-(L n)^2)) atTop atTop := by
  have hL2 : Tendsto (fun n : ℕ => L n^2/log n) atTop (𝓝 0) := by
    simpa [L,Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop))
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have H := Real.tendsto_exp_atTop.comp (hlog.const_mul_atTop (show 0<(1:ℝ)/2 by norm_num))
  apply tendsto_atTop_mono' atTop ?_ H
  filter_upwards [hL2.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),eventually_gt_atTop (1:ℕ)] with n h hn
  have hnR : (1:ℝ)<n := by exact_mod_cast hn
  have H' := (div_lt_iff₀ (Real.log_pos hnR)).mp h
  change exp ((1/2:ℝ)*log n) ≤ _
  rw [← Real.exp_log (show (0:ℝ)<n by linarith), ← Real.exp_add, Real.log_exp]
  exact Real.exp_le_exp.mpr (by linarith)

theorem canonical_positive : ∀ᶠ n in atTop, n.primeCounting < canonicalK n := by
  have H := (tendsto_nat_floor_atTop.comp canonical_raw_top).eventually_ge_atTop 1
  filter_upwards [H] with n hn
  change 1≤canonicalT n at hn
  unfold canonicalK
  omega

theorem canonical_range : ∀ᶠ n in atTop, n.primeCounting < canonicalK n ∧ canonicalK n≤n := by
  have hT : Tendsto (fun n : ℕ => (canonicalT n:ℝ)/n) atTop (𝓝 0) := by
    have H := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((show Tendsto (fun n => L n^2) atTop atTop by simpa [pow_two] using L_tendsto.atTop_mul_atTop₀ L_tendsto)))
    refine squeeze_zero' (Eventually.of_forall (fun n => by positivity)) ?_ H
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr
    rw [mul_comm]
    exact Nat.floor_le (by positivity)
  have HK := Param.prime_counting_density_zero.add hT
  simp only [zero_add] at HK
  filter_upwards [canonical_positive, HK.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),eventually_gt_atTop (0:ℕ)] with n hpos hsmall hn
  have H := (div_lt_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mp (show (canonicalK n:ℝ)/n < 1 by simpa [canonicalK, Nat.cast_add,add_div] using hsmall)
  exact ⟨hpos,by simpa using (show canonicalK n ≤ 1*n by exact_mod_cast H.le)⟩

theorem canonical_shape_power : Tendsto (fun n => S canonicalK n/(L n)^2) atTop (𝓝 1) := by
  have H : Tendsto (fun n : ℕ => (canonicalT n:ℝ)/((n:ℝ)*exp (-(L n)^2))) atTop (𝓝 1) := tendsto_nat_floor_div_atTop.comp canonical_raw_top
  have hlog := (Real.continuousAt_log (one_ne_zero : (1:ℝ)≠0)).tendsto.comp H
  have Hinverse : Tendsto (fun n : ℕ => ((L n)^2)⁻¹) atTop (𝓝 0) := ((show Tendsto (fun n => L n^2) atTop atTop by simpa [pow_two] using L_tendsto.atTop_mul_atTop₀ L_tendsto)).inv_tendsto_atTop
  have Z := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub (hlog.mul Hinverse)
  simp only [log_one,zero_mul,sub_zero] at Z
  apply Z.congr'
  filter_upwards [canonical_positive,L_tendsto.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n hpos hL hn
  have ht0 : (0:ℝ)<canonicalT n := by exact_mod_cast (show 0<canonicalT n by unfold canonicalK at hpos; omega)
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  change 1-log ((canonicalT n:ℝ)/((n:ℝ)*exp (-(L n)^2)))*(L n^2)⁻¹ = S canonicalK n/L n^2
  unfold S canonicalK excess
  rw [Nat.add_sub_cancel_left,Real.log_div ht0.ne' (by positivity : (n:ℝ)*exp (-(L n)^2)≠0),Real.log_mul hn0.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_div hn0.ne' ht0.ne']
  field_simp [hL.ne']
  ring

/-- The extension is equal to the original sequence on the selected indices. -/
noncomputable def extendSeq (φ k default : ℕ→ℕ) (n : ℕ) : ℕ := by
  classical
  exact if h : n ∈ Set.range φ then k (φ (Classical.choose h)) else default n

theorem extendSeq_eq (φ k default : ℕ→ℕ) (i : ℕ) : extendSeq φ k default (φ i)=k (φ i) := by
  classical
  have h : φ i ∈ Set.range φ := ⟨i,rfl⟩
  unfold extendSeq
  rw [dite_eq_left h,Classical.choose_spec h]

theorem eventually_extendSeq {φ k default : ℕ→ℕ} (hφ : StrictMono φ)
    {P : ℕ→ℕ→Prop} (h1 : ∀ᶠ i in atTop, P (φ i) (k (φ i)))
    (h2 : ∀ᶠ n in atTop, P n (default n)) :
    ∀ᶠ n in atTop, P n (extendSeq φ k default n) := by
  classical
  obtain ⟨i,hi⟩ := eventually_atTop.mp h1
  obtain ⟨N,hN⟩ := eventually_atTop.mp h2
  filter_upwards [eventually_ge_atTop (max (φ i) N)] with n hn
  by_cases h : n ∈ Set.range φ
  · obtain ⟨j,rfl⟩ := h
    rw [extendSeq_eq]
    have hji : i≤j := hφ.le_iff_le.mp ((le_max_left _ _).trans hn)
    exact hi j hji
  · unfold extendSeq
    rw [dite_eq_right h]
    exact hN n ((le_max_right _ _).trans hn)

end Erdos983Intermediate.Phase

namespace Erdos983Intermediate.Phase
open Filter Real
open scoped Topology

theorem tendsto_extendSeq {β : Type*} {φ k default : ℕ→ℕ} (hφ : StrictMono φ)
    {g : ℕ→ℕ→β} {l : Filter β}
    (h1 : Tendsto (fun i => g (φ i) (k (φ i))) atTop l)
    (h2 : Tendsto (fun n => g n (default n)) atTop l) :
    Tendsto (fun n => g n (extendSeq φ k default n)) atTop l := by
  refine tendsto_def.mpr ?_
  intro U hU
  exact eventually_extendSeq (P:=fun n x => g n x ∈ U) hφ (h1.eventually_mem hU) (h2.eventually_mem hU)

theorem phase_divergent_subseq (hmert : Param.PublishedTwoSidedMertens) (k φ : ℕ→ℕ)
    (hφ : StrictMono φ)
    (hk : ∀ᶠ i in atTop, (φ i).primeCounting < k (φ i) ∧ k (φ i)≤φ i)
    (hSL : Tendsto (fun i => S k (φ i)/L (φ i)) atTop atTop)
    (hS2 : Tendsto (fun i => S k (φ i)^2/(log (S k (φ i))*log (φ i))) atTop (𝓝 0)) :
    Tendsto (fun i => (f (k (φ i)) (φ i):ℝ)/Param.combinedScale (φ i) (S k (φ i))) atTop (𝓝 1) := by
  let k' := extendSeq φ k canonicalK
  have hw := Param.phase_power_window (A:=2) (by norm_num) (S:=S canonicalK)
    (by convert canonical_shape_power using 1; funext n; rw [← Real.rpow_natCast]; norm_num; rfl)
  have hk' : ∀ᶠ n in atTop, n.primeCounting<k' n ∧ k' n≤n := eventually_extendSeq (P:=fun n x => n.primeCounting<x ∧ x≤n) hφ hk canonical_range
  have hSL' : Tendsto (fun n => S k' n/L n) atTop atTop :=
    tendsto_extendSeq (g:=fun n x => log ((n:ℝ)/(excess n x:ℝ))/L n) hφ hSL hw.1
  have hS2' : Tendsto (fun n => S k' n^2/(log (S k' n)*log n)) atTop (𝓝 0) :=
    tendsto_extendSeq (g:=fun n x => (log ((n:ℝ)/(excess n x:ℝ)))^2/(log (log ((n:ℝ)/(excess n x:ℝ)))*log n)) hφ hS2 hw.2
  have H := erdos_983_superpolylog hmert k' hk' hSL' hS2'
  have H' := Param.combinedScale_large_bridge hSL'
  have J := H.div H' one_ne_zero
  rw [div_self one_ne_zero] at J
  have K : Tendsto (fun n => (f (k' n) n:ℝ)/Param.combinedScale n (S k' n)) atTop (𝓝 1) := by
    apply J.congr'
    filter_upwards [(Param.phaseScale_atTop hSL').eventually_gt_atTop 0] with n hn
    change (f (k' n) n:ℝ)/F (S k' n) (L n)/(Param.combinedScale n (S k' n)/F (S k' n) (L n)) = _
    rw [div_div_div_cancel_right₀ (show F (S k' n) (L n) ≠ 0 from hn.ne')]
  apply (K.comp hφ.tendsto_atTop).congr
  intro i
  simp only [Function.comp_apply,S,k',extendSeq_eq]

end Erdos983Intermediate.Phase

namespace Erdos983Intermediate.Phase
open Filter Real
open scoped Topology

theorem sparse_S_top {k : ℕ→ℕ} (hk : ∀ᶠ n in atTop, n.primeCounting<k n)
    (hsmall : Tendsto (fun n => (k n:ℝ)/(n:ℝ)) atTop (𝓝 0)) : Tendsto (S k) atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro B
  filter_upwards [hsmall.eventually (gt_mem_nhds (Real.exp_pos (-B))),hk,eventually_gt_atTop (1:ℕ)] with n hs hk' hn
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have htR : (0:ℝ)<excess n (k n) := by exact_mod_cast excess_pos hk'
  have htK : (excess n (k n):ℝ)≤k n := by exact_mod_cast Nat.sub_le (k n) n.primeCounting
  have H := (div_lt_iff₀ hnR).mp hs
  have J := mul_le_mul_of_nonneg_right htK (Real.exp_nonneg B)
  rw [Real.exp_neg] at H
  have K := (lt_inv_mul_iff₀ (Real.exp_pos B)).mp H
  unfold S
  exact (Real.le_log_iff_exp_le (div_pos hnR htR)).mpr ((le_div_iff₀ htR).mpr (by nlinarith only [K,J]))

theorem finite_subseq (ld : Param.PublishedLD) (mm : Param.PublishedMertens) (k φ : ℕ→ℕ)
    (hφ : StrictMono φ) (a : ℝ) (ha : 0≤a)
    (hk : ∀ᶠ n in atTop, n.primeCounting<k n)
    (hsmall : Tendsto (fun n => (k n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (hlim : Tendsto (fun i => S k (φ i)/L (φ i)) atTop (𝓝 a)) :
    Tendsto (fun i => (f (k (φ i)) (φ i):ℝ)/Param.combinedScale (φ i) (S k (φ i))) atTop (𝓝 1) := by
  have hN := hφ.tendsto_atTop
  have hS := (sparse_S_top hk hsmall).comp hN
  have hC : 0<a+1 := by linarith
  have hgrowth : ∀ᶠ i in atTop, (φ i:ℝ)*exp (-(a+1)*L (φ i)) ≤ (excess (φ i) (k (φ i)):ℝ) := by
    filter_upwards [hlim.eventually (gt_mem_nhds (show a<a+1 by linarith)),
      (L_tendsto.comp hN).eventually_gt_atTop 0,hN.eventually (excess_exp_eq_eventual k hk)] with i hi hl ht
    change 0<L (φ i) at hl
    have H := (div_lt_iff₀ hl).mp hi
    rw [ht]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by linarith)
  have H := fixed_exponent (N:=φ) (k:=k∘φ) ld mm hC ha hN (hN.eventually hk) (hsmall.comp hN) hlim hgrowth
  have J := Param.combinedScale_finite_bridge ha hN hS hlim
  have hc : Param.rateInverse a ≠ 0 := (lt_of_lt_of_le zero_lt_one (Param.rateInverse_spec ha).1).ne'
  have K := H.div J hc
  rw [div_self hc] at K
  apply K.congr'
  filter_upwards [(L_tendsto.comp hN).eventually_gt_atTop 0] with i hl
  change (f (k (φ i)) (φ i):ℝ)/L (φ i)/(Param.combinedScale (φ i) (S k (φ i))/L (φ i)) = _
  change 0<L (φ i) at hl
  rw [div_div_div_cancel_right₀ hl.ne']

/-- The unified moving shape estimate, including arbitrary oscillation between
finite and divergent logarithmic-excess regimes. -/
theorem erdos_983_combined (ld : Param.PublishedLD) (hmert : Param.PublishedTwoSidedMertens) (k : ℕ→ℕ)
    (hk : ∀ᶠ n in atTop, n.primeCounting<k n ∧ k n≤n)
    (hsmall : Tendsto (fun n => (k n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => S k n^2/(log (S k n)*log n)) atTop (𝓝 0)) :
    Tendsto (fun n => (f (k n) n:ℝ)/Param.combinedScale n (S k n)) atTop (𝓝 1) := by
  let g := fun n => (f (k n) n:ℝ)/Param.combinedScale n (S k n)
  let a := fun n => S k n/L n
  have hk' := hk.mono (fun _ H => H.1)
  have hS := sparse_S_top hk' hsmall
  have ha : ∀ᶠ n in atTop, 0≤a n := by
    filter_upwards [hS.eventually_gt_atTop 0,L_tendsto.eventually_gt_atTop 0] with n hs hl
    exact div_nonneg hs.le hl.le
  by_contra hn
  obtain ⟨U,hU,hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨φ,hφ,hφall⟩ := extraction_of_frequently_atTop (hbad.and_eventually ha)
  have hN := hφ.tendsto_atTop
  by_cases hd : Tendsto (a∘φ) atTop atTop
  · have H := phase_divergent_subseq hmert k φ hφ (hN.eventually hk) hd (hS2.comp hN)
    obtain ⟨i,hi⟩ := (H.eventually_mem hU).exists
    exact (hφall i).1 hi
  · rw [tendsto_atTop] at hd
    push Not at hd
    obtain ⟨B,hB⟩ := hd
    have hfreq : ∃ᶠ i in atTop, (a∘φ) i < B := hB
    obtain ⟨ψ,hψ,hψall⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨α,hα,χ,hχ,hlim⟩ := isCompact_Icc.tendsto_subseq
      (x:=a∘φ∘ψ) (fun i => ⟨(hφall (ψ i)).2,(hψall i).le⟩ : ∀ i, (a∘φ∘ψ) i ∈ Set.Icc 0 B)
    have H := finite_subseq ld (two_sided_implies_upper hmert) k (φ∘ψ∘χ) (hφ.comp (hψ.comp hχ)) α hα.1 hk' hsmall hlim
    obtain ⟨i,hi⟩ := (H.eventually_mem hU).exists
    exact (hφall (ψ (χ i))).1 hi

end Erdos983Intermediate.Phase
