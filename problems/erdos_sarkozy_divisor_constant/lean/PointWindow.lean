module
public import problems.erdos_sarkozy_divisor_constant.lean.TiltedLimits
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real MeasureTheory intervalIntegral
open scoped BigOperators Topology Interval

noncomputable def quarterWindow (L M α β:ℝ) : Finset ℕ :=
  (primeSet (L-α*M)).filter (fun p=>L-β*M≤ell p)

noncomputable def quarterCoord (L M α:ℝ) (p:ℕ) : ℝ := (L-ell p)/M-α

theorem quarterWindow_mem {L M α β:ℝ} {p:ℕ} (hM:0<M) (hab:α≤β)
    (hL:0≤L-β*M) : p∈quarterWindow L M α β ↔
    p.Prime ∧ 3≤p ∧ α*M≤L-ell p ∧ L-ell p≤β*M := by
  have hL':0≤L-α*M := by linarith only [hL,mul_le_mul_of_nonneg_right hab hM.le]
  unfold quarterWindow
  rw [mem_filter,mem_primeSet_iff hL']
  constructor
  · rintro ⟨⟨hp,h3,hup⟩,hlo⟩
    exact ⟨hp,h3,by linarith only [hup],by linarith only [hlo]⟩
  · rintro ⟨hp,h3,hlo,hup⟩
    exact ⟨⟨hp,h3,by linarith only [hlo]⟩,by linarith only [hup]⟩

theorem quarterWindow_coord_bounds {L M α β:ℝ} (hM:0<M) (hab:α≤β)
    (hL:0≤L-β*M) {p:ℕ} (hp:p∈quarterWindow L M α β) :
    0≤quarterCoord L M α p ∧ quarterCoord L M α p≤β-α := by
  obtain ⟨_,_,hlo,hup⟩:=(quarterWindow_mem hM hab hL).mp hp
  unfold quarterCoord
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ hM).mpr hlo),sub_le_sub_right ((div_le_iff₀ hM).mpr hup) α⟩

theorem quarterWindow_tail {L M α β C t:ℝ} (hM:0<M) (hab:α≤β)
    (hL:0≤L-β*M) (ht:0≤t) (htb:t≤β-α)
    (hC:∀ z:ℝ,0≤z→|(∑ p∈primeSet z,(1:ℝ)/p)-z|≤C) :
    |tailWeight (quarterWindow L M α β) (quarterCoord L M α) (fun p=>(1:ℝ)/p) t - M*(β-α-t)|≤2*C+1 := by
  let P:=quarterWindow L M α β
  let A:=primeSet (L-(α+t)*M)
  let B:=(primeSet (L-β*M)).filter (fun p=>ell p<L-β*M)
  have hz:0≤L-(α+t)*M := by linarith only [hL,mul_le_mul_of_nonneg_right (show α+t≤β by linarith only [htb]) hM.le]
  have hB:B⊆A := (filter_subset _ _).trans (primeSet_mono hL (by linarith only [mul_le_mul_of_nonneg_right (show α+t≤β by linarith only [htb]) hM.le]))
  have hEq : P.filter (fun p=>t≤quarterCoord L M α p)=A\B := by
    ext p
    change p∈P.filter (fun p=>t≤quarterCoord L M α p) ↔ p∈primeSet (L-(α+t)*M) \ ((primeSet (L-β*M)).filter (fun p=>ell p<L-β*M))
    rw [mem_filter,Finset.mem_sdiff,mem_filter]
    rw [quarterWindow_mem hM hab hL,mem_primeSet_iff hz,mem_primeSet_iff hL]
    unfold quarterCoord
    constructor
    · rintro ⟨⟨hp,h3,hlo,hup⟩,htp⟩
      have J:α+t≤(L-ell p)/M:=by linarith only [htp]
      have K: (α+t)*M≤L-ell p:=(le_div_iff₀ hM).mp J
      refine ⟨⟨hp,h3,by linarith only [K]⟩,?_⟩
      rintro ⟨_,hbad⟩
      linarith only [hup,hbad]
    · rintro ⟨⟨hp,h3,hup⟩,hnB⟩
      have hlo:L-β*M≤ell p:=by
        by_contra! h
        exact hnB ⟨⟨hp,h3,h.le⟩,h⟩
      have J: (α+t)*M≤L-ell p:=by linarith only [hup]
      have K:α+t≤(L-ell p)/M:=(le_div_iff₀ hM).mpr J
      refine ⟨⟨hp,h3,?_,by linarith only [hlo]⟩,by linarith only [K]⟩
      linarith only [J,mul_nonneg ht hM.le]
  have htail : tailWeight P (quarterCoord L M α) (fun p=>(1:ℝ)/p) t = ∑ p∈A\B,(1:ℝ)/p := by
    rw [←hEq,tailWeight,sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases h:t≤quarterCoord L M α p
    · rw [ite_eq_left h,Set.indicator_of_mem h]
    · rw [ite_eq_right h,Set.indicator_of_notMem h]
  have hsum : (∑ p∈A\B,(1:ℝ)/p) + ∑ p∈B,(1:ℝ)/p = ∑ p∈A,(1:ℝ)/p := sum_sdiff hB
  have hA:=abs_le.mp (hC (L-(α+t)*M) hz)
  have hB':=abs_le.mp (primeSet_strict_discrepancy hC hL)
  rw [htail]
  exact abs_le.mpr ⟨by linarith only [hA.1,hB'.2,hsum],by linarith only [hA.2,hB'.1,hsum]⟩

theorem quarterWindow_weighted_error (hm:PublishedMertens) {α β:ℝ} (hab:α≤β)
    {f f':ℝ→ℝ} (hf:∀ t,HasDerivAt f (f' t) t) (hfc:Continuous f')
    {B:ℝ} (hB:0≤B) (hb:∀ t∈Set.Icc (0:ℝ) (β-α),|f' t|≤B) :
    ∃ C:ℝ,0≤C ∧ ∀ L M:ℝ,0<M→0≤L-β*M→
    |(∑ p∈quarterWindow L M α β,(1:ℝ)/p*f (quarterCoord L M α p)) - M*(∫ t in 0..β-α,f t)|≤C := by
  obtain ⟨C,hC,hdis⟩:=prime_cut_harmonic_uniform hm
  change ∀ z:ℝ,0≤z→|(∑ p∈primeSet z,(1:ℝ)/p)-z|≤C at hdis
  have hv:0≤β-α:=sub_nonneg.mpr hab
  refine ⟨(2*C+1)*(|f 0|+B*(β-α)),by positivity,?_⟩
  intro L M hM hL
  exact weighted_finite (quarterWindow L M α β) (quarterCoord L M α) (fun p=>(1:ℝ)/p)
    hv (fun p hp=>quarterWindow_coord_bounds hM hab hL hp) (by positivity : 0≤2*C+1) hB
    (fun t ht=>quarterWindow_tail hM hab hL ht.1 ht.2 hdis) hf hfc hb

theorem quarterWindow_weighted_tendsto (hm:PublishedMertens) {α β:ℝ} (hab:α≤β)
    {f f' F:ℝ→ℝ} (hf:∀ t,HasDerivAt f (f' t) t) (hfc:Continuous f')
    (hF:∀ t,HasDerivAt F (f t) t)
    {B:ℝ} (hB:0≤B) (hb:∀ t∈Set.Icc (0:ℝ) (β-α),|f' t|≤B)
    {L M:ℕ→ℝ} (hM:Tendsto M atTop atTop) (hL:∀ᶠ n in atTop,0≤L n-β*M n) :
    Tendsto (fun n=>(∑ p∈quarterWindow (L n) (M n) α β,(1:ℝ)/p*f (quarterCoord (L n) (M n) α p))/M n)
      atTop (𝓝 (F (β-α)-F 0)) := by
  obtain ⟨C,hC,herr⟩:=quarterWindow_weighted_error hm hab hf hfc hB hb
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t=>(hf t).continuousAt
  let G:=fun n=>(∑ p∈quarterWindow (L n) (M n) α β,(1:ℝ)/p*f (quarterCoord (L n) (M n) α p))
  have he:∀ᶠ n in atTop,|G n-M n*(F (β-α)-F 0)|≤C:=by
    filter_upwards [hM.eventually_gt_atTop 0,hL] with n hn hn'
    have J:=herr (L n) (M n) hn hn'
    rw [integral_eq_sub_of_hasDerivAt (fun t _=>hF t) (hc.intervalIntegrable _ _)] at J
    exact J
  have H := tendsto_bdd_div_atTop_nhds_zero (f:=fun n=>G n-M n*(F (β-α)-F 0))
    (b:= -C) (B:=C) (he.mono fun n hn=>(abs_le.mp hn).1) (he.mono fun n hn=>(abs_le.mp hn).2) hM
  have J:=H.add (tendsto_const_nhds : Tendsto (fun _ : ℕ=>F (β-α)-F 0) atTop (𝓝 _))
  rw [zero_add] at J
  apply J.congr'
  filter_upwards [hM.eventually_gt_atTop 0] with n hn
  change (G n-M n*(F (β-α)-F 0))/M n+(F (β-α)-F 0)=G n/M n
  field_simp [hn.ne']
  ring

#print axioms quarterWindow_weighted_tendsto
end ErdosSarkozySharp
