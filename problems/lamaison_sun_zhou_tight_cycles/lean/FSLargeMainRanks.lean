module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeMainShape
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargePieceComplements
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeRow0Extreme
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeClose
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open Finset

theorem fsLarge_main_next {P : FSLargePlan} {N a : ℕ} (hN : 0<N) (hL : 0<P.L)
    (ha : a<2*P.t+2) (i : Fin (P.d*N)) (hi : i.val=P.activeClass a) :
    (next i).val=P.activeClass a+1 ∧ (next i).val<P.d := by
  have hs : P.L+1<P.stride := by unfold FSLargePlan.stride;omega
  have H := fsLarge_aux_bound P ha hs
  have E : P.activeClass a+1=P.auxClass a (P.L+1) := by unfold FSLargePlan.activeClass FSLargePlan.auxClass;omega
  have H' : i.val+1<P.d := by rw [hi,E]; exact H
  have H'' : i.val+1<P.d*N := by
    have H := Nat.le_mul_of_pos_right P.d hN
    omega
  change (i.val+1)%(P.d*N)=P.activeClass a+1 ∧ (i.val+1)%(P.d*N)<P.d
  rw [Nat.mod_eq_of_lt H'',hi]
  exact ⟨rfl,by rw [E];exact H⟩

theorem fsLarge_main_H_ranks (P : FSLargePlan) {K N a j u z1 z2 : ℕ} (ht : 2≤P.t)
    (hL : 0<P.L) (hK : 2≤K) (hKN : K<N) (hNK : N<2*K) (hc : Nat.Coprime K N)
    (hk : 3≤P.d*K) (hn : P.d*K+2≤P.d*N) (ha : a<P.t) (i : Fin (P.d*N)) (hi : i.val=P.activeClass a)
    (hz1 : ((range K).filter (fun q=>fsLevel K N 0 q<P.cut1)).card=z1)
    (hz2 : ((range K).filter (fun q=>P.cut2≤fsLevel K N 0 q)).card=z2)
    (hT : fsLargeTargetEquations P K j u z1 z2) (hj : 2≤j) :
    rankPair (P.d*K) (P.ranks K N) i=(P.d*K,j) := by
  let E := edge (P.d*K) (next i)
  let D := P.orderData K N
  have hN : 3≤N := by omega
  obtain ⟨hval,hlt⟩ := fsLarge_main_next (by omega : 0<N) hL (by omega : a<2*P.t+2) i hi
  have ht1 : (next i).val<P.activeClass (2*P.t) := by
    rw [hval]
    have H := (fsLarge_activeClass_lt_iff P a (2*P.t)).mpr (by omega)
    have H' := Nat.mul_le_mul_right P.stride (show a+1≤2*P.t by omega)
    rw [Nat.succ_mul] at H'
    have hp : 1<P.stride := by unfold FSLargePlan.stride;omega
    unfold FSLargePlan.activeClass
    omega
  have ht2 : (next i).val<P.activeClass (2*P.t+1) := by
    have := (fsLarge_activeClass_lt_iff P (2*P.t) (2*P.t+1)).mpr (by omega)
    omega
  have hB : (next i).val≤P.activeClass P.t := by
    rw [hval]
    have := (fsLarge_activeClass_lt_iff P a P.t).mpr ha
    omega
  have h2 := fsLarge_piece_two_count P ht hKN (next i) hlt ht1
  have h9 := fsLarge_piece_nine_count P ht hKN (next i) hlt ht2
  rw [hz1] at h2
  rw [hz2] at h9
  change fsPieceCard D P.d K N E 2=z1 at h2
  change fsPieceCard D P.d K N E 9=z2 at h9
  have h1 := fsLarge_piece_one_count P (by omega) hKN hc (next i)
  have h10 := fsLarge_piece_ten_count P (by omega) hKN hc (next i)
  change fsPieceCard D P.d K N E 1=K*P.g1 at h1
  change fsPieceCard D P.d K N E 10=K*P.g3 at h10
  obtain ⟨hfirst,hsecond⟩ := fsLarge_main_H_shape P ht hK hKN hc hk hn ha i hi
  apply Prod.ext hfirst
  unfold fsLargeTargetEquations at hT
  cases hR : P.reversed
  · simp only [hR,Bool.false_eq_true,ite_false] at hT hsecond
    have h0 := fsLarge_extreme_row0_before P ht hK hKN hNK hc (next i) hlt 4 (Or.inr rfl) (by simp;exact hB)
    change fsPieceCard D P.d K N E 0=3*P.t/2 at h0
    change _=(fsLowerPiece D P.d K N E 3).card+1 at hsecond
    rw [fsLowerPiece_three,h0,h1,h2] at hsecond
    omega
  · simp only [hR,ite_true] at hT hsecond
    have hH := fsLarge_piece_H_union_count P ht hN hKN hc hR (next i)
    change fsPieceCard D P.d K N E 8+fsPieceCard D P.d K N E 11=K*P.t at hH
    dsimp [D] at hH
    change _=(fsLowerPiece D P.d K N E 8).card+1 at hsecond
    rw [fsLowerPiece_eight,h9,h10] at hsecond
    have hcard : E.card=P.d*K := edge_card (Nat.mul_le_mul_left P.d (by omega)) _
    rw [hcard] at hsecond
    omega

theorem fsLarge_main_B_ranks (P : FSLargePlan) {K N a j u z1 z2 : ℕ} (ht : 2≤P.t)
    (hL : 0<P.L) (hK : 2≤K) (hKN : K<N) (hNK : N<2*K) (hc : Nat.Coprime K N)
    (hk : 3≤P.d*K) (hn : P.d*K+2≤P.d*N) (ha : a<P.t) (i : Fin (P.d*N)) (hi : i.val=P.activeClass (P.t+a))
    (hz1 : ((range K).filter (fun q=>fsLevel K N 0 q<P.cut1)).card=z1)
    (hz2 : ((range K).filter (fun q=>P.cut2≤fsLevel K N 0 q)).card=z2)
    (hT : fsLargeTargetEquations P K j u z1 z2) (hu : u≤P.d*K) :
    rankPair (P.d*K) (P.ranks K N) i=(1,u) := by
  let E := edge (P.d*K) (next i)
  let D := P.orderData K N
  have hN : 3≤N := by omega
  obtain ⟨hval,hlt⟩ := fsLarge_main_next (by omega : 0<N) hL (by omega : P.t+a<2*P.t+2) i hi
  have ht1 : (next i).val<P.activeClass (2*P.t) := by
    rw [hval]
    have H' := Nat.mul_le_mul_right P.stride (show P.t+a+1≤2*P.t by omega)
    rw [Nat.succ_mul] at H'
    have hp : 1<P.stride := by unfold FSLargePlan.stride;omega
    unfold FSLargePlan.activeClass
    omega
  have ht2 : (next i).val<P.activeClass (2*P.t+1) := by
    have := (fsLarge_activeClass_lt_iff P (2*P.t) (2*P.t+1)).mpr (by omega)
    omega
  have hH : P.activeClass (P.t-1)<(next i).val := by
    rw [hval]
    have := (fsLarge_activeClass_lt_iff P (P.t-1) (P.t+a)).mpr (by omega)
    omega
  have h2 := fsLarge_piece_two_count P ht hKN (next i) hlt ht1
  have h9 := fsLarge_piece_nine_count P ht hKN (next i) hlt ht2
  rw [hz1] at h2
  rw [hz2] at h9
  change fsPieceCard D P.d K N E 2=z1 at h2
  change fsPieceCard D P.d K N E 9=z2 at h9
  have h1 := fsLarge_piece_one_count P (by omega) hKN hc (next i)
  have h10 := fsLarge_piece_ten_count P (by omega) hKN hc (next i)
  change fsPieceCard D P.d K N E 1=K*P.g1 at h1
  change fsPieceCard D P.d K N E 10=K*P.g3 at h10
  obtain ⟨hfirst,hsecond⟩ := fsLarge_main_B_shape P ht hK hKN hc hk hn ha i hi
  apply Prod.ext hfirst
  unfold fsLargeTargetEquations at hT
  cases hR : P.reversed
  · simp only [hR,Bool.false_eq_true,ite_false] at hT hsecond
    have h11 := fsLarge_extreme_row0_after P ht hK hKN hNK hc (next i) hlt 3 (Or.inl rfl) (by simp;exact hH)
    change fsPieceCard D P.d K N E 11=P.t/2 at h11
    change _+(fsUpperPiece D P.d K N E 8).card=P.d*K at hsecond
    rw [fsUpperPiece_eight,h9,h10,h11] at hsecond
    omega
  · simp only [hR,ite_true] at hT hsecond
    have hB := fsLarge_piece_B_union_count P ht hN hKN hc hR (next i)
    change fsPieceCard D P.d K N E 0+fsPieceCard D P.d K N E 3=K*P.t at hB
    change _+(fsUpperPiece D P.d K N E 3).card=P.d*K at hsecond
    rw [fsUpperPiece_three,h1,h2] at hsecond
    have hcard : E.card=P.d*K := edge_card (Nat.mul_le_mul_left P.d (by omega)) _
    rw [hcard] at hsecond
    omega

end LSZTightCycles.GeneralCycle
