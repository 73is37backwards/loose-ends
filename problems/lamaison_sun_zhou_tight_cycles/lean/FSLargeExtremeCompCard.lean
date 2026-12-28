module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeExtremeCompCount
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open Finset LSZTightCycles.ShortCycle

theorem fsLarge_comp_raw_card (P : FSLargePlan) {K N lo a : ℕ}
    (ht : 2≤P.t) (hL : 0<P.L) (hK : 2≤K) (hKN : K<N) (hNK : N<2*K)
    (hc : Nat.Coprime K N) (hlo : lo=0 ∨ lo=P.t) (ha : a<P.t)
    (i : Fin (P.d*N))
    (hi : i.val=P.d*(if a<P.t/2 then 2*(N-K) else N-K)+P.activeClass (lo+a)) :
    let D := P.orderData K N
    let j := incoming (P.d*K) i
    ((edge (P.d*K) (next i)).filter
       (fun x => fsLGroup D P.d x.val=fsLGroup D P.d j.val ∧
         fsLRaw D P.d K N j.val<fsLRaw D P.d K N x.val)).card =
      if a<P.t/2 then P.t+a else a := by
  dsimp only
  rw [fsLarge_comp_raw_filter P ht hL hK hKN hNK hc hlo ha i hi]
  have hd : 0<P.d := by have := fsLarge_d_ge P ht;omega
  have hN : 0<N := by omega
  have hC : ∀ c∈fsActiveClasses P lo P.t,c<P.d :=
    fun c hc => fsActiveClasses_bound (by rcases hlo with h|h <;> omega) hc
  have hC' : ∀ c∈fsActiveClasses P lo a,c<P.d :=
    fun c hc => fsActiveClasses_bound (by rcases hlo with h|h <;> omega) hc
  have haa : lo+a<2*P.t+2 := by rcases hlo with h|h <;> omega
  have hc0 : P.activeClass (lo+a)+1<P.d := by
    have H := fsLarge_aux_bound P haa (show P.L+1<P.stride by unfold FSLargePlan.stride;omega)
    unfold FSLargePlan.auxClass at H
    unfold FSLargePlan.activeClass
    omega
  have hval := fsLarge_after_val hL haa (q:=if a<P.t/2 then 2*(N-K) else N-K)
    (by split_ifs <;> omega) i hi
  have hpre (c : ℕ) (hm : c∈fsActiveClasses P lo a) : c<P.activeClass (lo+a) := by
    obtain ⟨p,hp,hp',rfl⟩ := fsActiveClasses_mem.mp hm
    exact (fsLarge_activeClass_lt_iff P p (lo+a)).mpr hp'
  by_cases he : a<P.t/2
  · rw [ite_eq_left he,ite_eq_left he]
    rw [ite_eq_left he] at hval
    have hdj : Disjoint (fsRowSet P.d K N (next i) 0 (fsActiveClasses P lo P.t))
        (fsRowSet P.d K N (next i) (N-K) (fsActiveClasses P lo a)) := by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨_,h0,_⟩ := mem_filter.mp hx
      obtain ⟨_,hR,_⟩ := mem_filter.mp hy
      omega
    rw [card_union_of_disjoint hdj,fsRowSet_card hd hN (by omega) (by omega) _ _ hC,
      fsRowSet_card hd hN (by omega) (by omega) _ _ hC',hval]
    have e0 : ((fsActiveClasses P lo P.t).filter
        (fun c=>fsInWindow (P.d*N) (P.d*K) (P.d*(2*(N-K))+(P.activeClass (lo+a)+1)) (P.d*0+c))) =
        fsActiveClasses P lo P.t := by
      apply filter_eq_self.mpr
      intro c hm
      simp only [Nat.mul_zero,zero_add]
      exact fsWindow_after_2R0 hK hKN hNK hc0 (hC c hm)
    have eR : ((fsActiveClasses P lo a).filter
        (fun c=>fsInWindow (P.d*N) (P.d*K) (P.d*(2*(N-K))+(P.activeClass (lo+a)+1)) (P.d*(N-K)+c))) =
        fsActiveClasses P lo a := by
      apply filter_eq_self.mpr
      intro c hm
      exact (fsWindow_after_2RR hK hKN hNK hc0 (hC' c hm)).mpr (Nat.le_of_lt (hpre c hm))
    rw [e0,eR,fsActiveClasses_card,fsActiveClasses_card]
  · rw [ite_eq_right he,ite_eq_right he]
    rw [ite_eq_right he] at hval
    rw [fsRowSet_card hd hN (by omega) (by omega) _ _ hC',hval]
    have e0 : ((fsActiveClasses P lo a).filter
        (fun c=>fsInWindow (P.d*N) (P.d*K) (P.d*(N-K)+(P.activeClass (lo+a)+1)) (P.d*0+c))) =
        fsActiveClasses P lo a := by
      apply filter_eq_self.mpr
      intro c hm
      simp only [Nat.mul_zero,zero_add]
      exact (fsWindow_after_R0 hK hKN hNK hc0 (hC' c hm)).mpr (Nat.le_of_lt (hpre c hm))
    rw [e0,fsActiveClasses_card]

end LSZTightCycles.GeneralCycle
