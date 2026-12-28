module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeGoodCore
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeMainRanks
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeTapeIsolation
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeGiantBounds
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeGroupCounts
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSFinalClosure
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open Finset

theorem fsLarge_plan_good (P : FSLargePlan) {K N W j u z1 z2 : ℕ}
    (ht : 2≤P.t) (hL : 0<P.L) (hK : 2≤K) (hKN : K<N) (hNK : N<2*K) (hc : Nat.Coprime K N)
    (hk : 3≤P.d*K) (hn : P.d*K+2≤P.d*N) (hcut1 : P.cut1≤N) (hcut2 : P.cut2≤N)
    (hz1 : z1<K) (hz2 : z2<K)
    (hz1c : ((range K).filter (fun q=>fsLevel K N 0 q<P.cut1)).card=z1)
    (hz2c : ((range K).filter (fun q=>P.cut2≤fsLevel K N 0 q)).card=z2)
    (hT : fsLargeTargetEquations P K j u z1 z2) (hgap : fsLargeGap P K W)
    (hj : 2≤j) (hu : u≤P.d*K)
    (S G tiny : Finset ℕ) (hGj : fsLargeNeighborhood P K W j S G) (hGu : fsLargeNeighborhood P K W u S G)
    (hS1 : 3*P.t/2+1∉S) (hS2 : P.d*K-3*P.t/2∉S)
    (htiny : ∀ s,P.t/2 ≤ s → s<3*P.t/2 → P.d*K-s∉tiny ∧ 1+s∉tiny)
    (hneutral : ∀ i : Fin (P.d*N), 5≤fsLGroup (P.orderData K N) P.d i.val →
      (rankPair (P.d*K) (P.ranks K N) i).1∉S ∧ (rankPair (P.d*K) (P.ranks K N) i).2∉S) :
    fsGoodTape (P.d*K) P.L S G tiny j u (tape (P.d*N) (P.d*K) (P.ranks K N)) := by
  have hd : 0<P.d := by have := fsLarge_d_ge P ht;omega
  have hN : 3≤N := by omega
  let D := P.orderData K N
  let R := P.ranks K N
  let T := tape (P.d*N) (P.d*K) R
  have hTlen : T.length=P.d*N := tape_length _ _ _
  refine ⟨?_,?_⟩
  · let i : Fin (P.d*N) := ⟨P.activeClass 0,(fsLarge_active_bound P (a:=0) (by omega)).trans_le (Nat.le_mul_of_pos_right _ (by omega))⟩
    have hic : i.val<P.d := fsLarge_active_bound P (by omega)
    have H := fsLarge_main_H_ranks P ht hL hK hKN hNK hc hk hn (by omega : 0<P.t) i rfl hz1c hz2c hT hj
    have Hiso := fsLarge_active_isolated P ht hK hKN hc hk hn (by omega : 0<2*P.t+2) i
      (Nat.mod_eq_of_lt hic) (Or.inl (Nat.div_eq_of_lt hic))
    refine ⟨i.val,by rw [hTlen];exact i.isLt,?_,Hiso⟩
    exact (fsPair_actual_lt R i.val i.isLt).trans H
  · intro l hl
    have hl' : l<P.d*N := by rwa [hTlen] at hl
    let i : Fin (P.d*N) := ⟨l,hl'⟩
    let p := rankPair (P.d*K) R i
    have hp : fsPair T l=p := fsPair_actual_lt R l hl'
    dsimp only
    rw [hp]
    intro hne
    have hp1lo : 1≤p.1 := by unfold p rankPair;omega
    have hp2lo : 1≤p.2 := by unfold p rankPair;omega
    have hp1hi : p.1≤P.d*K := by
      have H := rankCount_lt hn R i i (current_mem hk hn i)
      unfold p rankPair
      omega
    have hp2hi : p.2≤P.d*K := by
      have H := rankCount_lt hn R (next i) (incoming (P.d*K) i) (incoming_mem hk hn i)
      unfold p rankPair
      omega
    let g := fsLGroup D P.d i.val
    let q := i.val/P.d
    let c := i.val%P.d
    have hc' : c<P.d := Nat.mod_lt _ hd
    have idecomp : i.val=P.d*q+c := (Nat.div_add_mod i.val P.d).symm
    by_cases hgg : g<3
    · by_cases hq : q=0
      · have hi0 : i.val<P.d := by rw [idecomp,hq,Nat.mul_zero,Nat.zero_add];exact hc'
        have H := fsLarge_giant_bands P ht hK hKN hNK hc hk hn i hi0 rfl hgg
        let low := fun x=>K*P.g1+1≤x ∧ x+K*(P.g2+P.g3)≤P.d*K
        let high := fun x=>K*(P.g1+P.g2)+1≤x ∧ x+K*P.g3≤P.d*K
        change (if g=0 then low p.1 ∧ p.2=3*P.t/2+1 else if g=1 then high p.1 ∧ low p.2 else p.1+3*P.t/2=P.d*K ∧ high p.2) at H
        left
        by_cases hg0 : g=0
        · rw [ite_eq_left hg0] at H
          exact ⟨(fsLarge_low_good P hK hz1 hz2 hT hgap S G hGj hGu hp1lo hp1hi H.1.1 H.1.2).2,by rw [H.2];exact hS1⟩
        · by_cases hg1 : g=1
          · rw [ite_eq_right hg0,ite_eq_left hg1] at H
            exact ⟨(fsLarge_high_good P hK hz1 hz2 hT hgap S G hGj hGu hp1lo hp1hi H.1.1 H.1.2).2,
              (fsLarge_low_good P hK hz1 hz2 hT hgap S G hGj hGu hp2lo hp2hi H.2.1 H.2.2).2⟩
          · rw [ite_eq_right hg0,ite_eq_right hg1] at H
            have E : p.1=P.d*K-3*P.t/2 := by omega
            exact ⟨by rw [E];exact hS2,(fsLarge_high_good P hK hz1 hz2 hT hgap S G hGj hGu hp2lo hp2hi H.2.1 H.2.2).2⟩
      · exact False.elim (hne (fsLarge_giant_nonwrap_diagonal P ht hK hKN hc hk hn i hgg hq))
    · by_cases hH : g=3
      · have hgrp : P.group c=3 := hH
        obtain ⟨a,ha0,he⟩ := mem_image.mp ((fsLarge_group_H_iff P hc').mp hgrp)
        have ha : a<P.t := mem_range.mp ha0
        have hic : c=P.activeClass a := he.symm
        have Hiso (hrow : q=0 ∨ q=P.compRow K N a) := fsLarge_active_isolated P ht hK hKN hc hk hn (by omega : a<2*P.t+2) i hic hrow
        by_cases hq : q=0
        · have hi : i.val=P.activeClass a := by rw [idecomp,hq,Nat.mul_zero,Nat.zero_add,hic]
          right
          exact ⟨Hiso (Or.inl hq),Or.inl (fsLarge_main_H_ranks P ht hL hK hKN hNK hc hk hn ha i hi hz1c hz2c hT hj)⟩
        · by_cases hcomp : q=P.compRow K N a
          · have hi : i.val=P.d*(if a<P.t/2 then 2*(N-K) else N-K)+P.activeClass (0+a) := by
              rw [idecomp,hic,hcomp,FSLargePlan.compRow,ite_eq_left (by omega : a<2*P.t),ite_eq_left ha,Nat.zero_add]
            have H := fsLarge_comp_safe P ht hL hK hKN hNK hc hk hn hz1 hz2 hT hgap S G tiny hGj hGu htiny (Or.inl rfl) ha i hi
            right
            exact ⟨Hiso (Or.inr hcomp),Or.inr (Or.inr (Or.inl H))⟩
          · exact False.elim (hne (fsLarge_active_diagonal P ht hK hKN hNK hc hk hn hcut1 hcut2 (by omega : a<2*P.t+2) i hic hq hcomp))
      · by_cases hB : g=4
        · have hgrp : P.group c=4 := hB
          obtain ⟨a,ha0,he⟩ := mem_image.mp ((fsLarge_group_B_iff P hc').mp hgrp)
          have ha : a<P.t := mem_range.mp ha0
          have hic : c=P.activeClass (P.t+a) := he.symm
          have Hiso (hrow : q=0 ∨ q=P.compRow K N (P.t+a)) := fsLarge_active_isolated P ht hK hKN hc hk hn (by omega : P.t+a<2*P.t+2) i hic hrow
          by_cases hq : q=0
          · have hi : i.val=P.activeClass (P.t+a) := by rw [idecomp,hq,Nat.mul_zero,Nat.zero_add,hic]
            right
            exact ⟨Hiso (Or.inl hq),Or.inr (Or.inl (fsLarge_main_B_ranks P ht hL hK hKN hNK hc hk hn ha i hi hz1c hz2c hT hu))⟩
          · by_cases hcomp : q=P.compRow K N (P.t+a)
            · have hi : i.val=P.d*(if a<P.t/2 then 2*(N-K) else N-K)+P.activeClass (P.t+a) := by
                rw [idecomp,hic,hcomp,FSLargePlan.compRow,ite_eq_left (by omega : P.t+a<2*P.t),ite_eq_right (by omega : ¬P.t+a<P.t),
                  show P.t+a-P.t=a by omega]
              have H := fsLarge_comp_safe P ht hL hK hKN hNK hc hk hn hz1 hz2 hT hgap S G tiny hGj hGu htiny (Or.inr rfl) ha i hi
              right
              exact ⟨Hiso (Or.inr hcomp),Or.inr (Or.inr (Or.inl H))⟩
            · exact False.elim (hne (fsLarge_active_diagonal P ht hK hKN hNK hc hk hn hcut1 hcut2 (by omega : P.t+a<2*P.t+2) i hic hq hcomp))
        · left
          exact hneutral i (by omega : 5≤g)

end LSZTightCycles.GeneralCycle
