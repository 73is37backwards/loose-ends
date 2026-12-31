module
public import problems.erdos_sarkozy_divisor_constant.lean.NegShellCore
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical

theorem neg_quotient_log {n a:ℕ}(hn:0<n)(ha:0<a)(hdiv:a∣n):
    log ((n/a:ℕ):ℝ)=log (n:ℝ)-log (a:ℝ) := by
  have hq:0<n/a:=Nat.div_pos (Nat.le_of_dvd hn hdiv) ha
  have hprod:(n:ℝ)=(a:ℝ)*((n/a:ℕ):ℝ):=by
    exact_mod_cast (Nat.mul_div_cancel' hdiv).symm
  conv_rhs => rw [hprod,log_mul (by positivity) (by exact_mod_cast hq.ne')]
  ring

theorem neg_omitted_divides {n a p:ℕ}(hn:0<n)(ha:0<a)(hdiv:a∣n)
    (hp:p∈n.primeFactors)(hpa:p∉a.primeFactors):
    p∈(n/a).primeFactors := by
  obtain ⟨hpp,hpn,_⟩:=Nat.mem_primeFactors.mp hp
  have hq:0<n/a:=Nat.div_pos (Nat.le_of_dvd hn hdiv) ha
  have H:p∣a*(n/a):=by rwa [Nat.mul_div_cancel' hdiv]
  have hpd:=hpp.dvd_mul.mp H
  refine Nat.mem_primeFactors.mpr ⟨hpp,?_ ,hq.ne'⟩
  rcases hpd with h|h
  · exact False.elim (hpa (hpp.mem_primeFactors h ha.ne'))
  · exact h

theorem neg_high_forced {X n a j:ℕ}{C:ℝ}{B:ℕ}(hn:0<n)(hnX:n≤X)
    (ha:0<a)(hdiv:a∣n)(hA:NegBand X C B j a) :
    negHigh n j=negHigh a j := by
  classical
  have hsub := Nat.primeFactors_mono hdiv hn.ne'
  ext p
  simp only [negHigh,mem_filter]
  constructor
  · rintro ⟨hp,hplog⟩
    refine ⟨?_,hplog⟩
    by_contra hpa
    have H:=neg_omitted_divides hn ha hdiv hp hpa
    have hq:0<n/a:=Nat.div_pos (Nat.le_of_dvd hn hdiv) ha
    have hpn:=Nat.le_of_mem_primeFactors H
    have hlog:log (p:ℝ)≤log ((n/a:ℕ):ℝ):=log_le_log (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) (by exact_mod_cast hpn)
    rw [neg_quotient_log hn ha hdiv] at hlog
    have hcut:log (n:ℝ)≤log (X:ℝ):=log_le_log (by exact_mod_cast hn) (by exact_mod_cast hnX)
    have hgap:=hA.2.2.2.1
    unfold shellGap at hgap
    linarith
  · rintro ⟨hp,hplog⟩
    exact ⟨hsub hp,hplog⟩

theorem neg_support_repr {X n a j:ℕ}{C:ℝ}{B:ℕ}(hn:0<n)(hnX:n≤X)
    (ha:0<a)(hdiv:a∣n)(hA:NegBand X C B j a) :
    ∃ p∈n.primeFactors,3≤p∧2*negS j/C<log (p:ℝ)∧log (p:ℝ)≤2*negS j∧
      a.primeFactors=insert p (negHigh n j) := by
  classical
  obtain ⟨p,hp⟩:=card_eq_one.mp hA.2.2.2.2.1
  have hpm:p∈negLocal a j:=by rw [hp]; simp
  have hpa: p∈a.primeFactors:=(mem_filter.mp hpm).1
  refine ⟨p,Nat.primeFactors_mono hdiv hn.ne' hpa,hA.2.1 p hpa,hA.2.2.2.2.2.1 p hpm,(mem_filter.mp hpm).2,?_⟩
  rw [neg_high_forced hn hnX ha hdiv hA]
  ext q
  simp only [mem_insert,negHigh,mem_filter]
  constructor
  · intro hqa
    by_cases h:log (q:ℝ)≤2*negS j
    · have hq:q∈negLocal a j:=mem_filter.mpr ⟨hqa,h⟩
      rw [hp,mem_singleton] at hq
      exact Or.inl hq
    · exact Or.inr ⟨hqa,lt_of_not_ge h⟩
  · rintro (rfl|⟨h,_⟩)
    · exact hpa
    · exact h

theorem negEarlySmall_card {X n a₀ j₀:ℕ}{C:ℝ}{B:ℕ}
    (hC:1<C)(hn:0<n)(hnX:n≤X)(ha₀:0<a₀)(hd:a₀∣n)
    (hA:NegBand X C B j₀ a₀) :
    ((n.primeFactors.filter (fun p:ℕ=>2*negS j₀/C<log (p:ℝ)∧log (p:ℝ)≤2*negS j₀)).card:ℝ)≤C+1 := by
  classical
  obtain ⟨p₀,hp₀,hp3,hplo,hphi,hrepr⟩:=neg_support_repr hn hnX ha₀ hd hA
  let R:=n.primeFactors.filter (fun p:ℕ=>2*negS j₀/C<log (p:ℝ)∧log (p:ℝ)≤2*negS j₀)
  let T:=R.erase p₀
  have hT:T⊆(n/a₀).primeFactors:=by
    intro p hp
    have hpR:=mem_filter.mp (mem_erase.mp hp).2
    have hpnot:p∉a₀.primeFactors:=by
      rw [hrepr,mem_insert]
      rintro (h|h)
      · exact (mem_erase.mp hp).1 h
      · exact (not_lt_of_ge hpR.2.2) (mem_filter.mp h).2
    exact neg_omitted_divides hn ha₀ hd hpR.1 hpnot
  have hq:0<n/a₀:=Nat.div_pos (Nat.le_of_dvd hn hd) ha₀
  have hsum : ∑p∈T,log (p:ℝ)≤log ((n/a₀:ℕ):ℝ):=by
    calc
      _≤∑p∈(n/a₀).primeFactors,log (p:ℝ):=sum_le_sum_of_subset_of_nonneg hT
         (fun p hp _=>log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
      _=log ((∏p∈(n/a₀).primeFactors,p:ℕ):ℝ):=by
        rw [Nat.cast_prod,log_prod (fun p hp=>by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
      _≤_:=log_le_log (by exact_mod_cast (show 0<∏p∈(n/a₀).primeFactors,p from prod_pos (fun p hp=>(Nat.prime_of_mem_primeFactors hp).pos)))
            (by exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd (n/a₀)))
  have hlow:(T.card:ℝ)*(2*negS j₀/C)≤∑p∈T,log (p:ℝ):=by
    simpa using sum_le_sum (s:=T) (fun p hp=>((mem_filter.mp (mem_erase.mp hp).2).2.1).le)
  have hbound: log ((n/a₀:ℕ):ℝ)<2*negS j₀:=by
    rw [neg_quotient_log hn ha₀ hd]
    have H:log (n:ℝ)≤log (X:ℝ):=log_le_log (by exact_mod_cast hn) (by exact_mod_cast hnX)
    have hgap:=hA.2.2.2.1
    unfold shellGap at hgap
    linarith
  have hC0:0<C:=by linarith
  have hS0:=negS_pos j₀
  have hcard:(T.card:ℝ)<C:=by
    have H:(T.card:ℝ)*(2*negS j₀/C)<2*negS j₀:=hlow.trans_lt (hsum.trans_lt hbound)
    have HH:= (lt_div_iff₀ (by positivity : 0<2*negS j₀/C)).mpr H
    have hEq:2*negS j₀/(2*negS j₀/C)=C:=by field_simp [hS0.ne',hC0.ne']
    rwa [hEq] at HH
  have hR:R.card≤T.card+1:=by
    have H:p₀∈R:=mem_filter.mpr ⟨hp₀,hplo,hphi⟩
    unfold T
    rw [card_erase_of_mem H]
    omega
  have hR':(R.card:ℝ)≤(T.card:ℝ)+1:=by exact_mod_cast hR
  change (R.card:ℝ)≤C+1
  linarith

#print axioms neg_support_repr
#print axioms negEarlySmall_card
end ErdosSarkozySharp
