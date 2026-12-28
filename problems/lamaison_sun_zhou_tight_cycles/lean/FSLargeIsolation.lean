module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargePlanRanks
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset

theorem fsLarge_extreme_stable {K N q : ℕ} (hK : 2≤K) (hKN : K<N) (hNK : N<2*K)
    (hc : Nat.Coprime K N) (hq : q<N) (h0 : q≠0) (small : Prop) [Decidable small]
    (hs : q≠if small then 2*(N-K) else N-K) :
    (fsLevel K N 0 q=N-1 ∨ (fsLevel K N 0 q=N-2 ∧ small)) ↔
    (fsLevel K N 0 q+1=N-1 ∨ (fsLevel K N 0 q+1=N-2 ∧ small)) := by
  have hN : 0<N := by omega
  have hbound := fsLevel_bound (K:=K) (N:=N) (phase:=0) (q:=q) hN
  have hnw : fsLevel K N 0 q≠N-1 := fun H=>h0 ((fsLevel_at_wrap hN hc (by omega) hq).mp H)
  by_cases H : small
  · have hnot : fsLevel K N 0 q≠N-3 := by
      intro he
      have he' : fsLevel K N 0 q=fsLevel K N 0 (2*(N-K)) := by rw [he,fsLevel_antepenultimate hK hKN hNK hc]
      rw [ite_eq_left H] at hs
      exact hs (fsLevel_inj hN hc hq (by omega) he')
    simp only [H,and_true]
    omega
  · have hnot : fsLevel K N 0 q≠N-2 := by
      intro he
      have he' : fsLevel K N 0 q=fsLevel K N 0 (N-K) := by rw [he,fsLevel_penultimate hK hKN hc]
      exact hs ((fsLevel_inj hN hc hq (by omega) he').trans (ite_eq_right H).symm)
    simp only [H,and_false,or_false]
    omega

theorem fsLarge_cut_stable {K N q cut : ℕ} (hK : 2≤K) (hKN : K<N) (hc : Nat.Coprime K N)
    (hq : q<N) (hcut : cut≤N) (hs : q≠(cut*K)%N) :
    (fsLevel K N 0 q<cut) ↔ (fsLevel K N 0 q+1<cut) := by
  have hN : 1<N := by omega
  have hnot : fsLevel K N 0 q+1≠cut := by
    intro H
    have H' : fsLevel K N 0 q=fsLevel K N 0 ((cut*K)%N) := by
      rw [fsLarge_level_at hN hc (by omega) hcut]
      omega
    exact hs (fsLevel_inj (by omega) hc hq (Nat.mod_lt _ (by omega)) H')
  omega

theorem fsLarge_nonwrap_level {D : FSLargeOrderData} {d K N : ℕ} (hd : 0<d) (hN : 1<N)
    (hc : Nat.Coprime K N) (i : Fin (d*N))
    (hp : D.phase (fsLGroup D d i.val)<N)
    (hq : i.val/d≠D.phase (fsLGroup D d i.val)) : fsLLevel D d K N i.val+1<N := by
  have hq' : i.val/d<N := (Nat.div_lt_iff_lt_mul hd).mpr (by simp [mul_comm])
  have H := fsLevel_bound (K:=K) (N:=N) (phase:=D.phase (fsLGroup D d i.val)) (q:=i.val/d) (by omega)
  have hne : fsLLevel D d K N i.val≠N-1 := fun h=>hq ((fsLevel_at_wrap (by omega) hc hp hq').mp h)
  unfold fsLLevel at hne ⊢
  omega

theorem fsLarge_active_diagonal (P : FSLargePlan) {K N a : ℕ} (ht : 2≤P.t)
    (hK : 2≤K) (hKN : K<N) (hNK : N<2*K) (hc : Nat.Coprime K N)
    (hk : 3≤P.d*K) (hn : P.d*K+2≤P.d*N) (hcut1 : P.cut1≤N) (hcut2 : P.cut2≤N)
    (ha : a<2*P.t+2) (i : Fin (P.d*N)) (hi : i.val%P.d=P.activeClass a)
    (hq0 : i.val/P.d≠0) (hqc : i.val/P.d≠P.compRow K N a) :
    (rankPair (P.d*K) (P.ranks K N) i).1=(rankPair (P.d*K) (P.ranks K N) i).2 := by
  let D := P.orderData K N
  let j := incoming (P.d*K) i
  have hd : 0<P.d := by have := fsLarge_d_ge P ht;omega
  have hN : 3≤N := by omega
  have hg (c : ℕ) (hc' : c<P.d) : D.group c<P.d*N := fsLarge_group_bound P ht hN hc'
  have g : fsLGroup D P.d i.val=if a<P.t then 3 else if a<2*P.t then 4 else if a=2*P.t then 5 else 6 := by
    change P.group (i.val%P.d)=_
    rw [hi,fsLarge_group_active]
  have g' : fsLGroup D P.d j.val=fsLGroup D P.d i.val := by
    change fsLGroup D P.d ((i.val+P.d*K)%(P.d*N))=_
    exact fsLGroup_step hd (by omega)
  have hp0 : D.phase (fsLGroup D P.d i.val)=0 := by
    change P.phase K N _=0
    unfold FSLargePlan.phase
    have H : fsLGroup D P.d i.val<7 := by rw [g]; split_ifs <;> omega
    rw [ite_eq_left H]
  have hq : i.val/P.d<N := (Nat.div_lt_iff_lt_mul hd).mpr (by calc
    i.val < P.d*N := i.isLt
    _ = N*P.d := mul_comm _ _)
  have hlev : fsLLevel D P.d K N i.val=fsLevel K N 0 (i.val/P.d) := by unfold fsLLevel; rw [hp0]
  have hnwrap := fsLarge_nonwrap_level hd (by omega : 1<N) hc i (by rw [hp0];omega) (by rw [hp0];exact hq0)
  have hlevJ : fsLLevel D P.d K N j.val=fsLLevel D P.d K N i.val+1 := by
    change fsLLevel D P.d K N ((i.val+P.d*K)%(P.d*N))=_
    rw [fsLLevel_step hd (by omega) hc,Nat.mod_eq_of_lt hnwrap]
  have hjmod : j.val%P.d=i.val%P.d := fs_incoming_mod hd (by omega) i
  have hidx : P.activeIndex (i.val%P.d)=a := by rw [hi,fsLarge_active_index]
  have hidxJ : P.activeIndex (j.val%P.d)=a := by rw [hjmod,hidx]
  apply fsL_diagonal_same_piece hd (by omega) hKN hc hk hn hg i hnwrap
  change fsLPiece D P.d K N i.val=fsLPiece D P.d K N j.val
  by_cases hH : a<P.t
  · have g1 : fsLGroup D P.d i.val=3 := by rw [g,ite_eq_left hH]
    have g2 : fsLGroup D P.d j.val=3 := g'.trans g1
    have H := fsLarge_extreme_stable hK hKN hNK hc hq hq0 (a<P.t/2) (by
      unfold FSLargePlan.compRow at hqc
      rwa [ite_eq_left (by omega : a<2*P.t),ite_eq_left hH] at hqc)
    rw [fsLarge_piece_H P ht hN g1,fsLarge_piece_H P ht hN g2,hidx,hidxJ,hlevJ,hlev]
    by_cases J : fsLevel K N 0 (i.val/P.d)=N-1 ∨ (fsLevel K N 0 (i.val/P.d)=N-2 ∧ a<P.t/2)
    · rw [ite_eq_left J,ite_eq_left (H.mp J)]
    · rw [ite_eq_right J,ite_eq_right (fun h=>J (H.mpr h))]
  · by_cases hB : a<2*P.t
    · have g1 : fsLGroup D P.d i.val=4 := by rw [g,ite_eq_right hH,ite_eq_left hB]
      have g2 : fsLGroup D P.d j.val=4 := g'.trans g1
      have H := fsLarge_extreme_stable hK hKN hNK hc hq hq0 (a-P.t<P.t/2) (by
        unfold FSLargePlan.compRow at hqc
        rwa [ite_eq_left hB,ite_eq_right hH] at hqc)
      rw [fsLarge_piece_B P ht hN g1,fsLarge_piece_B P ht hN g2,hidx,hidxJ,hlevJ,hlev]
      by_cases J : fsLevel K N 0 (i.val/P.d)=N-1 ∨ (fsLevel K N 0 (i.val/P.d)=N-2 ∧ a-P.t<P.t/2)
      · rw [ite_eq_left J,ite_eq_left (H.mp J)]
      · rw [ite_eq_right J,ite_eq_right (fun h=>J (H.mpr h))]
    · by_cases hM : a=2*P.t
      · have g1 : fsLGroup D P.d i.val=5 := by rw [g,ite_eq_right hH,ite_eq_right hB,ite_eq_left hM]
        have g2 : fsLGroup D P.d j.val=5 := g'.trans g1
        have H := fsLarge_cut_stable hK hKN hc hq hcut1 (by unfold FSLargePlan.compRow at hqc; rwa [ite_eq_right hB,ite_eq_left hM] at hqc)
        rw [fsLarge_piece_M P ht g1 (Or.inl rfl),fsLarge_piece_M P ht g2 (Or.inl rfl),hlevJ,hlev]
        simp only [ite_true]
        by_cases J : fsLevel K N 0 (i.val/P.d)<P.cut1
        · rw [ite_eq_left J,ite_eq_left (H.mp J)]
        · rw [ite_eq_right J,ite_eq_right (fun h=>J (H.mpr h))]
      · have g1 : fsLGroup D P.d i.val=6 := by rw [g,ite_eq_right hH,ite_eq_right hB,ite_eq_right hM]
        have g2 : fsLGroup D P.d j.val=6 := g'.trans g1
        have H := fsLarge_cut_stable hK hKN hc hq hcut2 (by unfold FSLargePlan.compRow at hqc; rwa [ite_eq_right hB,ite_eq_right hM] at hqc)
        rw [fsLarge_piece_M P ht g1 (Or.inr rfl),fsLarge_piece_M P ht g2 (Or.inr rfl),hlevJ,hlev]
        simp only [show (6:ℕ)≠5 by decide,ite_false]
        by_cases J : fsLevel K N 0 (i.val/P.d)<P.cut2
        · rw [ite_eq_left J,ite_eq_left (H.mp J)]
        · rw [ite_eq_right J,ite_eq_right (fun h=>J (H.mpr h))]

theorem fsLarge_aux_diagonal (P : FSLargePlan) {K N a s : ℕ} (ht : 2≤P.t)
    (hK : 2≤K) (hKN : K<N) (hc : Nat.Coprime K N) (hk : 3≤P.d*K) (hn : P.d*K+2≤P.d*N)
    (hs : s<P.stride) (hL : s≠P.L) (i : Fin (P.d*N)) (hi : i.val%P.d=P.auxClass a s)
    (hrow : i.val/P.d=0 ∨ i.val/P.d=P.compRow K N a) :
    (rankPair (P.d*K) (P.ranks K N) i).1=(rankPair (P.d*K) (P.ranks K N) i).2 := by
  let D := P.orderData K N
  let j := incoming (P.d*K) i
  have hd : 0<P.d := by have := fsLarge_d_ge P ht;omega
  have hN : 3≤N := by omega
  have hg (c : ℕ) (hc' : c<P.d) : D.group c<P.d*N := fsLarge_group_bound P ht hN hc'
  have g : fsLGroup D P.d i.val=7+P.auxClass a s := by
    change P.group (i.val%P.d)=_
    rw [hi,fsLarge_group_aux P hs hL]
  have g' : fsLGroup D P.d j.val=fsLGroup D P.d i.val := by
    change fsLGroup D P.d ((i.val+P.d*K)%(P.d*N))=_
    exact fsLGroup_step hd (by omega)
  have hp : D.phase (fsLGroup D P.d i.val)<N := by
    change P.phase K N (P.group (i.val%P.d))<N
    rw [hi,fsLarge_phase_aux P hs hL]
    split_ifs <;> omega
  have hnp : i.val/P.d≠D.phase (fsLGroup D P.d i.val) := by
    change i.val/P.d≠P.phase K N (P.group (i.val%P.d))
    rw [hi]
    obtain ⟨H1,H2⟩ := fsLarge_aux_phase_ne P (K:=K) (N:=N) hs hL
    rcases hrow with H|H <;> rw [H] <;> exact Ne.symm ‹_›
  have hnwrap := fsLarge_nonwrap_level hd (by omega : 1<N) hc i hp hnp
  apply fsL_diagonal_same_piece hd (by omega) hKN hc hk hn hg i hnwrap
  change fsLPiece D P.d K N i.val=fsLPiece D P.d K N j.val
  rw [fsLarge_piece_aux P (by rw [g];omega),fsLarge_piece_aux P (by rw [g',g];omega)]

end LSZTightCycles.GeneralCycle
