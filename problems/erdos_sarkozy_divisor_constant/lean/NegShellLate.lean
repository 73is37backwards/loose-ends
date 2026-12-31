module
public import problems.erdos_sarkozy_divisor_constant.lean.NegShellEarly
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical

/-- Each late divisor is specified by the boundary q of its high prime suffix
and its one local prime p. The latter lies in a single factor-C log window. -/
theorem neg_late_key {X n a j₀ j:ℕ}{C:ℝ}{B:ℕ}
    (hC:1<C)(hn:0<n)(hnX:n≤X)(ha:0<a)(hd:a∣n)
    (hA:NegBand X C B j a)(hj:C*negS j₀≤negS j)
    (Q:Finset ℕ)(hQ:Q=negHigh n j₀) :
    ∃ q∈Q,∃ p∈Q.filter (fun p:ℕ=>log (q:ℝ)/C<log (p:ℝ)∧log (p:ℝ)≤log (q:ℝ)),
      a.primeFactors=insert p (Q.filter (fun u=>q<u)) := by
  classical
  obtain ⟨p,hp,hp3,hplo,hphi,hrepr⟩:=neg_support_repr hn hnX ha hd hA
  have hc0:0<C:=by linarith
  have hs0:=negS_pos j₀
  have hlo:2*negS j₀≤2*negS j/C:=(le_div_iff₀ hc0).mpr (by nlinarith)
  have hs:negS j₀≤negS j:=by nlinarith
  have hpQ:p∈Q:=by
    rw [hQ]
    exact mem_filter.mpr ⟨hp,hlo.trans_lt hplo⟩
  let R:=Q\negHigh n j
  have hpR:p∈R:=by
    refine mem_sdiff.mpr ⟨hpQ,?_⟩
    intro h
    exact (not_lt_of_ge hphi) (mem_filter.mp h).2
  let q:=R.max' ⟨p,hpR⟩
  have hqR:q∈R:=max'_mem _ _
  have hqQ:q∈Q:=(mem_sdiff.mp hqR).1
  have hqN:q∈n.primeFactors:=by
    have H:=hqQ
    rw [hQ] at H
    exact (mem_filter.mp H).1
  have hqlog:log (q:ℝ)≤2*negS j:=by
    by_contra! h
    exact (mem_sdiff.mp hqR).2 (mem_filter.mpr ⟨hqN,h⟩)
  have hhigh:negHigh n j=Q.filter (fun u=>q<u):=by
    ext u
    constructor
    · intro hu
      have huN: u∈n.primeFactors:=(mem_filter.mp hu).1
      have huQ:u∈Q:=by
        rw [hQ]
        exact mem_filter.mpr ⟨huN,by linarith [(mem_filter.mp hu).2,hs]⟩
      have hlog:log (q:ℝ)<log (u:ℝ):=hqlog.trans_lt (mem_filter.mp hu).2
      have hqu:(q:ℝ)<u:=(log_lt_log_iff (by exact_mod_cast (Nat.prime_of_mem_primeFactors hqN).pos)
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors huN).pos)).mp hlog
      exact mem_filter.mpr ⟨huQ,by exact_mod_cast hqu⟩
    · intro hu
      by_contra hnot
      have hR:u∈R:=mem_sdiff.mpr ⟨(mem_filter.mp hu).1,hnot⟩
      have H:=le_max' R u hR
      exact (not_lt_of_ge H) (mem_filter.mp hu).2
  refine ⟨q,hqQ,p,mem_filter.mpr ⟨hpQ,?_ ,?_⟩,hrepr.trans (congrArg (insert p) hhigh)⟩
  · exact (div_le_div_of_nonneg_right hqlog hc0.le).trans_lt hplo
  · have hpq:p≤q:=le_max' R p hpR
    exact log_le_log (by exact_mod_cast (show 0<p by omega)) (by exact_mod_cast hpq)

theorem neg_late_total {X n a₀ j₀:ℕ}{C:ℝ}{B:ℕ}
    (hC:1<C)(hn:0<n)(hnX:n≤X)(ha₀:0<a₀)(hd:a₀∣n)
    (hA:NegBand X C B j₀ a₀)
    (F:Finset ℕ)(hF:∀a∈F,0<a∧a∣n∧∃j:ℕ,C*negS j₀≤negS j∧NegBand X C B j a) :
    F.card≤1+(negHigh n j₀).card*(2*B+1) := by
  classical
  let Q:=negHigh n j₀
  have heq:Q=negHigh a₀ j₀:=neg_high_forced hn hnX ha₀ hd hA
  have hQ:∀p∈Q,3≤p:=by
    intro p hp
    rw [heq] at hp
    exact hA.2.1 p (mem_filter.mp hp).1
  have hcap:∀k:ℕ,(Q.filter (fun p:ℕ=>negBin C p=k)).card≤B:=by
    rw [heq]
    exact hA.2.2.2.2.2.2
  let W:ℕ→Finset ℕ:=fun q=>Q.filter (fun p:ℕ=>log (q:ℝ)/C<log (p:ℝ)∧log (p:ℝ)≤log (q:ℝ))
  have hW:∀q∈Q,(W q).card≤2*B:=by
    intro q hq
    exact neg_window_card hC Q B hQ hcap (log_pos (by exact_mod_cast (show 1<q by linarith [hQ q hq])))
  have hrep:∀a∈F,∃z:Sigma (fun _ : ℕ=>ℕ),z∈Q.sigma W ∧
      a.primeFactors=insert z.2 (Q.filter (fun p=>z.1<p)):=by
    intro a ha
    obtain ⟨ha0,had,j,hj,hAb⟩:=hF a ha
    obtain ⟨q,hq,p,hp,hkey⟩:=neg_late_key hC hn hnX ha0 had hAb hj Q rfl
    exact ⟨⟨q,p⟩,mem_sigma.mpr ⟨hq,hp⟩,hkey⟩
  let zfun:ℕ→Sigma (fun _ : ℕ=>ℕ):=fun a=>if h:a∈F then (hrep a h).choose else ⟨0,0⟩
  have hz:∀a∈F,zfun a∈Q.sigma W∧a.primeFactors=insert (zfun a).2 (Q.filter (fun p=>(zfun a).1<p)):=by
    intro a ha
    simpa only [zfun,dite_eq_left ha] using (hrep a ha).choose_spec
  have hsq:∀a∈F,Squarefree a:=by
    intro a ha
    obtain ⟨_,_,_,_,h⟩:=hF a ha
    exact h.1
  have hc:F.card≤(Q.sigma W).card:=card_le_card_of_injOn zfun (fun a ha=>(hz a ha).1) (by
    intro a ha b hb he
    apply neg_sqfree_support_inj (hsq a ha) (hsq b hb)
    rw [(hz a ha).2,(hz b hb).2,he])
  have hprod:(Q.sigma W).card≤Q.card*(2*B):=by
    rw [card_sigma]
    calc
      _≤∑q∈Q,2*B:=sum_le_sum hW
      _=_:=by simp
  change F.card≤1+Q.card*(2*B+1)
  exact hc.trans (hprod.trans ((Nat.mul_le_mul_left Q.card (by omega : 2*B≤2*B+1)).trans (by omega)))

#print axioms neg_late_key
#print axioms neg_late_total
end ErdosSarkozySharp
