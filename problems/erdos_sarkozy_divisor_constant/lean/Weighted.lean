module
public import problems.erdos_sarkozy_divisor_constant.lean.PrimeCut
public import problems.erdos_sarkozy_divisor_constant.lean.WeightedFinite
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators Interval

noncomputable def primeSet (z:ℝ) : Finset ℕ :=
  (primeCut z).primesLE.filter (fun p=>3≤p)

noncomputable def weightedPrimeSum (L v:ℝ) (f:ℝ→ℝ) : ℝ :=
  ∑ p∈primeSet (v*L),(1:ℝ)/p*f (ell p/L)

theorem ell_pos_of_three {p:ℕ} (hp:3≤p) : 0<ell p := by
  have hpR:(3:ℝ)≤p := by exact_mod_cast hp
  have h:exp 1<(p:ℝ) := exp_one_lt_three.trans_le hpR
  unfold ell
  exact log_pos ((lt_log_iff_exp_lt (by linarith)).2 h)

theorem mem_primeSet_iff {p:ℕ} {z:ℝ} (hz:0≤z) :
    p∈primeSet z ↔ p.Prime ∧ 3≤p ∧ ell p≤z := by
  unfold primeSet
  simp only [mem_filter,Nat.mem_primesLE]
  constructor
  · intro h
    exact ⟨h.1.2,h.2,(primeCut_iff (by omega : 2≤p) hz).mp h.1.1⟩
  · intro h
    exact ⟨⟨(primeCut_iff (by omega : 2≤p) hz).mpr h.2.2,h.1⟩,h.2.1⟩

theorem primeSet_mono {z t:ℝ} (hz:0≤z) (hzt:z≤t) :
    primeSet z⊆primeSet t := by
  intro p hp
  rcases (mem_primeSet_iff hz).mp hp with ⟨hP,h3,he⟩
  exact (mem_primeSet_iff (hz.trans hzt)).mpr ⟨hP,h3,he.trans hzt⟩

theorem primeSet_strict_discrepancy {C:ℝ}
    (hC:∀ z:ℝ,0≤z→|(∑ p∈primeSet z,(1:ℝ)/p)-z|≤C)
    {z:ℝ} (hz:0≤z) :
    |(∑ p∈(primeSet z).filter (fun p=>ell p<z),(1:ℝ)/p)-z|≤C+1 := by
  let P:=primeSet z
  let E:=P.filter (fun p=>¬ell p<z)
  have heq : ∀ p∈E, ell p=z := by
    intro p hp
    obtain ⟨hp,hp'⟩:=mem_filter.mp hp
    exact le_antisymm ((mem_primeSet_iff hz).mp hp).2.2 (le_of_not_gt hp')
  have hcard : E.card≤1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    have hp3:=((mem_primeSet_iff hz).mp ((mem_filter.mp hp).1)).2.1
    have hq3:=((mem_primeSet_iff hz).mp ((mem_filter.mp hq).1)).2.1
    exact ell_inj (by omega) (by omega) ((heq p hp).trans (heq q hq).symm)
  have hs : ∑ p∈E,(1:ℝ)/p ≤ 1 := by
    calc
      _ ≤ ∑ _p∈E,(1:ℝ) := sum_le_sum (fun p hp=>by
        have h3:=((mem_primeSet_iff hz).mp ((mem_filter.mp hp).1)).2.1
        have hR:(1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
        exact (div_le_iff₀ (by linarith : 0<(p:ℝ))).2 (by simpa using hR))
      _ ≤ 1 := by simpa using (show (E.card:ℝ)≤1 by exact_mod_cast hcard)
  have hnon : 0≤∑ p∈E,(1:ℝ)/p := sum_nonneg (fun _ _=>by positivity)
  have hadd := sum_filter_add_sum_filter_not P (fun p=>ell p<z) (fun p=>(1:ℝ)/p)
  have h := abs_le.mp (hC z hz)
  change |(∑ p∈P.filter (fun p=>ell p<z),(1:ℝ)/p)-z|≤C+1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem prime_tail_discrepancy {C L v t:ℝ} (hL:0<L) (ht:0≤t) (htv:t≤v)
    (hC:∀ z:ℝ,0≤z→|(∑ p∈primeSet z,(1:ℝ)/p)-z|≤C) :
    |tailWeight (primeSet (v*L)) (fun p=>ell p/L) (fun p=>(1:ℝ)/p) t - L*(v-t)|≤2*C+1 := by
  let P:=primeSet (v*L)
  let Q:=primeSet (t*L)
  have hz:0≤v*L := mul_nonneg (ht.trans htv) hL.le
  have htL:0≤t*L:=mul_nonneg ht hL.le
  have hQ : P.filter (fun p=>ell p/L<t)=Q.filter (fun p=>ell p<t*L) := by
    ext p
    simp only [mem_filter,div_lt_iff₀ hL]
    constructor
    · intro h
      have hp := (mem_primeSet_iff hz).mp h.1
      exact ⟨(mem_primeSet_iff htL).mpr ⟨hp.1,hp.2.1,h.2.le⟩,h.2⟩
    · intro h
      exact ⟨primeSet_mono htL (mul_le_mul_of_nonneg_right htv hL.le) h.1,h.2⟩
  have htEq : tailWeight P (fun p=>ell p/L) (fun p=>(1:ℝ)/p) t =
      ∑ p∈P.filter (fun p=>¬ell p/L<t),(1:ℝ)/p := by
    unfold tailWeight
    rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases h:ell p/L<t
    · simp [h]
    · have hmem : t ∈ Set.Iic (ell p/L) := le_of_not_gt h
      simp [Set.indicator_of_mem hmem,h]
  have hsum := sum_filter_add_sum_filter_not P (fun p=>ell p/L<t) (fun p=>(1:ℝ)/p)
  rw [hQ,←htEq] at hsum
  have h1:=abs_le.mp (hC (v*L) hz)
  have h2:=abs_le.mp (primeSet_strict_discrepancy hC htL)
  change |tailWeight P (fun p=>ell p/L) (fun p=>(1:ℝ)/p) t-L*(v-t)|≤_
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem weighted_prime_error (hm:PublishedMertens) {f f':ℝ→ℝ}
    (hf:∀ t,HasDerivAt f (f' t) t) (hfc:Continuous f')
    {B:ℝ} (hB:0≤B) (hb:∀ t∈Set.Icc (0:ℝ) 1, |f' t|≤B) :
    ∃ C:ℝ,0≤C ∧ ∀ L v:ℝ,0<L→0≤v→v≤1→
    |weightedPrimeSum L v f-L*(∫ t in 0..v,f t)|≤C := by
  obtain ⟨C,hC,hM⟩:=prime_cut_harmonic_uniform hm
  change ∀ z:ℝ,0≤z→|(∑ p∈primeSet z,(1:ℝ)/p)-z|≤C at hM
  refine ⟨(2*C+1)*(|f 0|+B), by positivity,?_⟩
  intro L v hL hv hv1
  have hU (p:ℕ) (hp:p∈primeSet (v*L)) : 0≤ell p/L ∧ ell p/L≤v := by
    have hm := (mem_primeSet_iff (mul_nonneg hv hL.le)).mp hp
    exact ⟨div_nonneg (ell_pos_of_three hm.2.1).le hL.le,(div_le_iff₀ hL).mpr hm.2.2⟩
  have h := weighted_finite (primeSet (v*L)) (fun p=>ell p/L) (fun p=>(1:ℝ)/p) hv hU
    (by positivity : 0≤2*C+1) hB (fun t ht=>prime_tail_discrepancy hL ht.1 ht.2 hM)
    hf hfc (fun t ht=>hb t ⟨ht.1,ht.2.trans hv1⟩)
  exact h.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))

theorem weighted_prime_tendsto (hm:PublishedMertens) {f f' F:ℝ→ℝ}
    (hf:∀ t,HasDerivAt f (f' t) t) (hfc:Continuous f')
    (hF:∀ t,HasDerivAt F (f t) t)
    {B:ℝ} (hB:0≤B) (hb:∀ t∈Set.Icc (0:ℝ) 1, |f' t|≤B)
    {L v:ℕ→ℝ} {v0:ℝ} (hL:Tendsto L atTop atTop)
    (hv:∀ᶠ n in atTop,0≤v n ∧ v n≤1) (hlim:Tendsto v atTop (𝓝 v0)) :
    Tendsto (fun n=>weightedPrimeSum (L n) (v n) f/L n) atTop (𝓝 (F v0-F 0)) := by
  obtain ⟨C,hC,herr⟩:=weighted_prime_error hm hf hfc hB hb
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t=>(hf t).continuousAt
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t=>(hF t).continuousAt
  have he : ∀ᶠ n in atTop, |weightedPrimeSum (L n) (v n) f-L n*(F (v n)-F 0)|≤C := by
    filter_upwards [hL.eventually_gt_atTop 0,hv] with n hn hn'
    have h:=herr (L n) (v n) hn hn'.1 hn'.2
    rw [integral_eq_sub_of_hasDerivAt (fun t _=>hF t) (hc.intervalIntegrable _ _)] at h
    exact h
  have hd := tendsto_bdd_div_atTop_nhds_zero (f:=fun n=>weightedPrimeSum (L n) (v n) f-L n*(F (v n)-F 0))
    (b:= -C) (B:=C) (he.mono fun n hn=>(abs_le.mp hn).1) (he.mono fun n hn=>(abs_le.mp hn).2) hL
  have hFil : Tendsto (fun n=>F (v n)-F 0) atTop (𝓝 (F v0-F 0)) :=
    (hFc.continuousAt.tendsto.comp hlim).sub tendsto_const_nhds
  have hsum := hd.add hFil
  rw [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  field_simp [hn.ne']
  ring

theorem primeSet_cutoff {z:ℕ} (hz:3≤z) :
    primeSet (ell z)=z.primesLE.filter (fun p=>3≤p) := by
  ext p
  simp only [mem_filter,Nat.mem_primesLE]
  rw [mem_primeSet_iff (ell_pos_of_three hz).le]
  constructor
  · rintro ⟨hp,hp3,he⟩
    refine ⟨⟨?_,hp⟩,hp3⟩
    by_contra! h
    exact (not_lt_of_ge he) (ell_strictMono (by omega) h)
  · rintro ⟨⟨hpz,hp⟩,hp3⟩
    refine ⟨hp,hp3,?_⟩
    rcases hpz.eq_or_lt with he|he
    · simp [he]
    · exact (ell_strictMono (by omega) he).le

theorem weightedPrimeSum_cutoff {L:ℝ} {z:ℕ} (hL:0<L) (hz:3≤z) (f:ℝ→ℝ) :
    weightedPrimeSum L (ell z/L) f =
      ∑ p∈z.primesLE.filter (fun p=>3≤p),(1:ℝ)/p*f (ell p/L) := by
  unfold weightedPrimeSum
  rw [div_mul_cancel₀ _ hL.ne',primeSet_cutoff hz]

#print axioms weighted_prime_error
#print axioms weighted_prime_tendsto
end ErdosSarkozySharp
