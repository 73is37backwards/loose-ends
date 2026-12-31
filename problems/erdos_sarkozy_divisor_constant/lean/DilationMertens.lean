module
public import problems.erdos_sarkozy_divisor_constant.lean.Weighted
public import problems.erdos_sarkozy_divisor_constant.lean.WeightedVariation
public import problems.erdos_sarkozy_divisor_constant.lean.Scalar
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators Interval

theorem reverse_prime_tail {C L t:ℝ} (ht:0≤t) (htL:t≤L)
    (hC:∀ z:ℝ,0≤z→|(∑ p∈primeSet z,(1:ℝ)/p)-z|≤C) :
    |tailWeight (primeSet L) (fun p=>L-ell p) (fun p=>(1:ℝ)/p) t - (L-t)|≤C := by
  have hz:0≤L-t:=sub_nonneg.mpr htL
  have hL:0≤L:=ht.trans htL
  have he : (primeSet L).filter (fun p=>t≤L-ell p)=primeSet (L-t) := by
    ext p
    rw [mem_filter,mem_primeSet_iff hL,mem_primeSet_iff hz]
    constructor
    · rintro ⟨⟨hp,h3,hpl⟩,hpt⟩
      exact ⟨hp,h3,by linarith⟩
    · rintro ⟨hp,h3,hpt⟩
      exact ⟨⟨hp,h3,by linarith⟩,by linarith⟩
  have hsum : tailWeight (primeSet L) (fun p=>L-ell p) (fun p=>(1:ℝ)/p) t =
      ∑ p∈primeSet (L-t),(1:ℝ)/p := by
    rw [←he,tailWeight,sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases h:t≤L-ell p
    · rw [ite_eq_left h,Set.indicator_of_mem h]
    · rw [ite_eq_right h,Set.indicator_of_notMem h]
  rw [hsum]
  exact hC _ hz

theorem reverse_prime_variation (hm:PublishedMertens) :
    ∃ C:ℝ,0≤C ∧ ∀ L:ℝ,0≤L→∀ {f f':ℝ→ℝ},
      (∀ t,HasDerivAt f (f' t) t)→Continuous f'→
      |(∑ p∈primeSet L,(1:ℝ)/p*f (L-ell p))-(∫ t in 0..L,f t)|
      ≤ C*(|f 0|+∫ t in 0..L,|f' t|) := by
  obtain ⟨C,hC,hM⟩:=prime_cut_harmonic_uniform hm
  change ∀ z:ℝ,0≤z→|(∑ p∈primeSet z,(1:ℝ)/p)-z|≤C at hM
  refine ⟨C,hC,?_⟩
  intro L hL f f' hf hfc
  have hu (p:ℕ) (hp:p∈primeSet L) : 0≤L-ell p ∧ L-ell p≤L := by
    have H:=(mem_primeSet_iff hL).mp hp
    exact ⟨sub_nonneg.mpr H.2.2,sub_le_self _ (ell_pos_of_three H.2.1).le⟩
  have hd := weighted_finite_variation (primeSet L) (fun p=>L-ell p) (fun p=>(1:ℝ)/p)
    (L:=1) hL hu hC (fun t ht=>by simpa only [one_mul] using reverse_prime_tail ht.1 ht.2 hM) hf hfc
  simpa only [one_mul] using hd

theorem reverse_prime_decreasing (hm:PublishedMertens) :
    ∃ C:ℝ,0≤C ∧ ∀ L:ℝ,0≤L→∀ {f f':ℝ→ℝ},
      (∀ t,HasDerivAt f (f' t) t)→Continuous f'→
      (∀ t∈Set.Icc 0 L,f' t≤0)→0≤f 0→f 0≤1→0≤f L→
      (∑ p∈primeSet L,(1:ℝ)/p*f (L-ell p)) ≤ (∫ t in 0..L,f t)+C := by
  obtain ⟨C,hC,hM⟩:=prime_cut_harmonic_uniform hm
  change ∀ z:ℝ,0≤z→|(∑ p∈primeSet z,(1:ℝ)/p)-z|≤C at hM
  refine ⟨2*C,by positivity,?_⟩
  intro L hL f f' hf hfc hdec h0 h01 hL0
  have hu (p:ℕ) (hp:p∈primeSet L) : 0≤L-ell p ∧ L-ell p≤L := by
    have H:=(mem_primeSet_iff hL).mp hp
    exact ⟨sub_nonneg.mpr H.2.2,sub_le_self _ (ell_pos_of_three H.2.1).le⟩
  have hd := weighted_finite_decreasing (primeSet L) (fun p=>L-ell p) (fun p=>(1:ℝ)/p)
    (L:=1) hL hu hC (fun t ht=>by simpa only [one_mul] using reverse_prime_tail ht.1 ht.2 hM)
    hf hfc hdec h0 h01 hL0
  rw [one_mul] at hd
  linarith [(abs_le.mp hd).2]

theorem forward_prime_decreasing (hm:PublishedMertens) :
    ∃ C:ℝ,0≤C ∧ ∀ L:ℝ,0≤L→∀ {f f':ℝ→ℝ},
      (∀ t,HasDerivAt f (f' t) t)→Continuous f'→
      (∀ t∈Set.Icc 0 L,f' t≤0)→0≤f 0→f 0≤1→0≤f L→
      (∑ p∈primeSet L,(1:ℝ)/p*f (ell p)) ≤ (∫ t in 0..L,f t)+C := by
  obtain ⟨C,hC,hM⟩:=prime_cut_harmonic_uniform hm
  change ∀ z:ℝ,0≤z→|(∑ p∈primeSet z,(1:ℝ)/p)-z|≤C at hM
  refine ⟨2*(2*C+1),by positivity,?_⟩
  intro L hL f f' hf hfc hdec h0 h01 hL0
  have hu (p:ℕ) (hp:p∈primeSet L) : 0≤ell p ∧ ell p≤L := by
    have H:=(mem_primeSet_iff hL).mp hp
    exact ⟨(ell_pos_of_three H.2.1).le,H.2.2⟩
  have hd := weighted_finite_decreasing (primeSet L) ell (fun p=>(1:ℝ)/p) (L:=1)
    hL hu (by positivity : 0≤2*C+1)
    (fun t ht=>by simpa only [mul_one,div_one,one_mul] using
      prime_tail_discrepancy (L:=1) (by norm_num) ht.1 ht.2 hM)
    hf hfc hdec h0 h01 hL0
  rw [one_mul] at hd
  linarith [(abs_le.mp hd).2]

theorem full_prime_sum_le {n:ℕ} (hn:2≤n) (f:ℕ→ℝ) (hf:f 2≤1) :
    (∑ p∈n.primesLE,(1:ℝ)/p*f p) ≤
      (∑ p∈n.primesLE.filter (fun p=>3≤p),(1:ℝ)/p*f p)+1/2 := by
  let P:=n.primesLE
  have h2:2∈P:=Nat.mem_primesLE.mpr ⟨hn,Nat.prime_two⟩
  have he : P.filter (fun p=>3≤p)=P.erase 2 := by
    ext p
    simp only [mem_filter,mem_erase]
    have H : p∈P→2≤p := fun h=>(Nat.mem_primesLE.mp h).2.two_le
    constructor
    · intro h; exact ⟨by omega,h.1⟩
    · intro h; exact ⟨h.2,by have := H h.2; omega⟩
  have hs:=sum_erase_add P (fun p:ℕ=>(1:ℝ)/p*f p) h2
  change ∑ p∈P,(1:ℝ)/p*f p ≤ _
  rw [show n.primesLE.filter (fun p=>3≤p)=P.erase 2 from he]
  norm_num at hs
  simp only [one_div]
  linarith

private theorem dec_exp_deriv (r t:ℝ) :
    HasDerivAt (fun x:ℝ=>exp (-r*x)) (-r*exp (-r*t)) t := by
  convert (((hasDerivAt_id t).const_mul (-r))).exp using 1
  · rfl
  · simp only [id_eq]
    ring

private theorem dec_exp_integral {r L:ℝ} (hr:0<r) :
    (∫ t in 0..L,exp (-r*t))≤1/r := by
  have hc : Continuous (fun t:ℝ=>exp (-r*t)) := by fun_prop
  have hd (t:ℝ) : HasDerivAt (fun x:ℝ=>-(exp (-r*x))/r) (exp (-r*t)) t := by
    convert (dec_exp_deriv r t).neg.div_const r using 1
    field_simp [hr.ne']
  have he := integral_eq_sub_of_hasDerivAt (fun t _=>hd t) (hc.intervalIntegrable 0 L)
  rw [he]
  simp only [mul_zero,exp_zero]
  have h := div_nonneg (exp_pos (-r*L)).le hr.le
  rw [neg_div,neg_div]
  linarith

theorem reverse_exp_prime_sum (hm:PublishedMertens) :
    ∃ C:ℝ,0≤C ∧ ∀ n:ℕ,3≤n→∀ r:ℝ,0<r→
      (∑ p∈n.primesLE,(1:ℝ)/p*exp (-r*(ell n-ell p)))≤1/r+C := by
  obtain ⟨C,hC,hM⟩:=reverse_prime_decreasing hm
  refine ⟨C+1/2,by positivity,?_⟩
  intro n hn r hr
  have hL:0<ell n:=ell_pos_of_three hn
  have hfc:Continuous (fun t:ℝ=>-r*exp (-r*t)) := by fun_prop
  have hf := hM (ell n) hL.le (dec_exp_deriv r) hfc
    (fun t _=>mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le)
    (by positivity : 0≤exp (-r*0)) (by simp) (exp_pos _).le
  have h2:exp (-r*(ell n-ell 2))≤1 := by
    have hmono:ell (2:ℕ)≤ell n:=(ell_strictMono (by norm_num) (by omega : 2<n)).le
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hmono))
  have hs:=full_prime_sum_le (by omega : 2≤n) (fun p=>exp (-r*(ell n-ell p))) h2
  rw [primeSet_cutoff hn] at hf
  linarith [dec_exp_integral (L:=ell n) hr]

private theorem mellin_deriv (s t:ℝ) :
    HasDerivAt (fun x:ℝ=>exp (-s*exp x)) (-s*exp t*exp (-s*exp t)) t := by
  convert (((hasDerivAt_exp t).const_mul (-s))).exp using 1
  ring

private theorem mellin_integral {s L:ℝ} (hs:0<s) (hs1:s≤1) (hL:0≤L) :
    (∫ t in 0..L,exp (-s*exp t))≤log (1/s)+1 := by
  let T:=log (1/s)
  have hT:0≤T:=log_nonneg (by exact (le_div_iff₀ hs).mpr (by simpa using hs1))
  have hc:Continuous (fun t:ℝ=>exp (-s*exp t)) := by fun_prop
  have hb (v:ℝ) (hv:0≤v) : (∫ t in 0..v,exp (-s*exp t))≤v := by
    calc
      _≤∫ _t in 0..v,(1:ℝ) :=
        intervalIntegral.integral_mono_on hv (hc.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) (fun t _=>exp_le_one_iff.mpr (by nlinarith [exp_pos t]))
      _=v:=by simp
  by_cases h:L≤T
  · linarith [hb L hL]
  · have hTL:T≤L:=le_of_not_ge h
    have he (t:ℝ) : s*exp t=exp (t-T) := by
      unfold T
      rw [exp_sub,exp_log (by positivity : 0<(1:ℝ)/s)]
      field_simp [hs.ne']
    have hbound (t:ℝ) (ht:t∈Set.Icc T L) : exp (-s*exp t)≤exp (-(t-T)) := by
      rw [exp_le_exp,neg_mul,he]
      linarith [add_one_le_exp (t-T)]
    have hc' : Continuous (fun t:ℝ=>exp (-(t-T))) := by fun_prop
    have hint : (∫ t in T..L,exp (-(t-T)))≤1 := by
      have hd (t:ℝ):HasDerivAt (fun x:ℝ=>-exp (-(x-T))) (exp (-(t-T))) t:=by
        convert ((((hasDerivAt_id t).sub_const T).neg).exp).neg using 1
        · rfl
        · simp only [Pi.neg_apply,id_eq]
          ring
      rw [integral_eq_sub_of_hasDerivAt (fun t _=>hd t) (hc'.intervalIntegrable _ _)]
      simp only [sub_self,neg_zero,exp_zero]
      linarith [exp_pos (-(L-T))]
    have htail := (intervalIntegral.integral_mono_on hTL (hc.intervalIntegrable _ _)
      (hc'.intervalIntegrable _ _) hbound).trans hint
    rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 T)
      (hc.intervalIntegrable T L)]
    linarith [hb T hT]

theorem mellin_prime_sum (hm:PublishedMertens) :
    ∃ C:ℝ,0≤C ∧ ∀ n:ℕ,3≤n→∀ s:ℝ,0<s→s≤1→
      (∑ p∈n.primesLE,(1:ℝ)/p*exp (-s*log (p:ℝ)))≤log (1/s)+C := by
  obtain ⟨C,hC,hM⟩:=forward_prime_decreasing hm
  refine ⟨C+3/2,by positivity,?_⟩
  intro n hn s hs hs1
  have hL:0<ell n:=ell_pos_of_three hn
  have hfc:Continuous (fun t:ℝ=>-s*exp t*exp (-s*exp t)) := by fun_prop
  have hf := hM (ell n) hL.le (mellin_deriv s) hfc
    (fun t _=>mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le) (exp_pos _).le)
    (by positivity : 0≤exp (-s*exp 0)) (exp_le_one_iff.mpr (by simp; linarith)) (exp_pos _).le
  rw [primeSet_cutoff hn] at hf
  have he : (∑ p∈n.primesLE.filter (fun p=>3≤p),(1:ℝ)/p*exp (-s*log (p:ℝ))) =
      ∑ p∈n.primesLE.filter (fun p=>3≤p),(1:ℝ)/p*exp (-s*exp (ell p)) := by
    apply sum_congr rfl
    intro p hp
    have hp3:3≤p:=(mem_filter.mp hp).2
    have hpR:(1:ℝ)<p:=by exact_mod_cast (show 1<p by omega)
    rw [ell,exp_log (log_pos hpR)]
  have hs' := full_prime_sum_le (by omega : 2≤n) (fun p=>exp (-s*log (p:ℝ)))
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (log_nonneg (by norm_num))))
  rw [he] at hs'
  linarith [mellin_integral hs hs1 hL.le]
#print axioms reverse_exp_prime_sum
#print axioms mellin_prime_sum
end ErdosSarkozySharp
