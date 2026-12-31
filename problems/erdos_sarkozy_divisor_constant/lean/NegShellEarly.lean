module
public import problems.erdos_sarkozy_divisor_constant.lean.NegShellSupport
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical

theorem neg_sqfree_support_inj {a b:ℕ}(ha:Squarefree a)(hb:Squarefree b)
    (h:a.primeFactors=b.primeFactors):a=b:=by
  rw [←Nat.prod_primeFactors_of_squarefree ha,←Nat.prod_primeFactors_of_squarefree hb,h]

theorem neg_early_single {X n a₀ j₀ j:ℕ}{C:ℝ}{B:ℕ}
    (hC:1<C)(hn:0<n)(hnX:n≤X)(ha₀:0<a₀)(hd:a₀∣n)
    (hA:NegBand X C B j₀ a₀)(hj:j₀≤j)
    (F:Finset ℕ)(hF:∀a∈F,0<a∧a∣n∧NegBand X C B j a) :
    F.card≤⌈C⌉₊+1+2*B := by
  classical
  let Q:=negHigh n j₀
  let R:=n.primeFactors.filter (fun p:ℕ=>2*negS j₀/C<log (p:ℝ)∧log (p:ℝ)≤2*negS j₀)
  let W:=Q.filter (fun p:ℕ=>2*negS j/C<log (p:ℝ)∧log (p:ℝ)≤2*negS j)
  have heq:Q=negHigh a₀ j₀:=neg_high_forced hn hnX ha₀ hd hA
  have hQ:∀p∈Q,3≤p:=by
    intro p hp
    rw [heq] at hp
    exact hA.2.1 p (mem_filter.mp hp).1
  have hQcap:∀k:ℕ,(Q.filter (fun p:ℕ=>negBin C p=k)).card≤B:=by
    rw [heq]
    exact hA.2.2.2.2.2.2
  have hW:W.card≤2*B:=neg_window_card hC Q B hQ hQcap (by positivity [negS_pos j])
  have hRr: (R.card:ℝ)≤C+1:=negEarlySmall_card hC hn hnX ha₀ hd hA
  have hR:R.card≤⌈C⌉₊+1:=by
    have H:C≤(⌈C⌉₊:ℝ):=Nat.le_ceil _
    exact_mod_cast (show (R.card:ℝ)≤(⌈C⌉₊:ℝ)+1 by linarith)
  have hrep:∀a∈F,∃p∈R∪W,a.primeFactors=insert p (negHigh n j):=by
    intro a ha
    obtain ⟨ha0,had,hAb⟩:=hF a ha
    obtain ⟨p,hp,hp3,hplo,hphi,he⟩:=neg_support_repr hn hnX ha0 had hAb
    refine ⟨p,?_ ,he⟩
    by_cases h:p∈Q
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨h,hplo,hphi⟩))
    · have hnot:log (p:ℝ)≤2*negS j₀:=by
        by_contra! h'
        exact h (mem_filter.mpr ⟨hp,h'⟩)
      have hmon:2*negS j₀/C≤2*negS j/C:=div_le_div_of_nonneg_right (by linarith [negS_mono hj]) (by linarith)
      exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hp,hmon.trans_lt hplo,hnot⟩))
  let pfun:ℕ→ℕ:=fun a=>if h:a∈F then (hrep a h).choose else 0
  have hp:∀a∈F,pfun a∈R∪W∧a.primeFactors=insert (pfun a) (negHigh n j):=by
    intro a ha
    dsimp [pfun]; rw [dite_eq_left ha]
    exact (hrep a ha).choose_spec
  have hcard:F.card≤(R∪W).card:=card_le_card_of_injOn pfun
    (fun a ha=>(hp a ha).1) (by
      intro a ha b hb he
      apply neg_sqfree_support_inj (hF a ha).2.2.1 (hF b hb).2.2.1
      rw [(hp a ha).2,(hp b hb).2,he])
  exact hcard.trans ((card_union_le R W).trans (Nat.add_le_add hR hW))

theorem neg_early_labels {C:ℝ}(hC:1<C){j j₀:ℕ}(hj:j₀≤j)
    (he:negS j<C*negS j₀):j∈Ico j₀ (j₀+⌈log C/log 2⌉₊):=by
  have hp0:=negS_pos j₀
  have hC0:0<C:=by linarith
  have hlog0:0<log (2:ℝ):=log_pos (by norm_num)
  have H:=log_lt_log (negS_pos j) he
  rw [log_mul hC0.ne' hp0.ne'] at H
  unfold negS at H
  rw [log_pow,log_pow] at H
  have hlt : ((j-j₀:ℕ):ℝ)<log C/log 2:=by
    apply (lt_div_iff₀ hlog0).mpr
    rw [Nat.cast_sub hj]
    linarith
  have hlt':j-j₀<⌈log C/log 2⌉₊:=by
    exact_mod_cast (hlt.trans_le (Nat.le_ceil _))
  exact mem_Ico.mpr ⟨hj,by omega⟩

#print axioms neg_early_single
#print axioms neg_early_labels
end ErdosSarkozySharp
