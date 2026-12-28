module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeBounds
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargePlanRanks
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset

theorem fsLarge_rank_lower_residues {D : FSLargeOrderData} {d K N : ℕ} (hN : 0<N) (hKN : K<N)
    (hc : Nat.Coprime K N) (i v : Fin (d*N)) (C : Finset ℕ) (hC : ∀ c∈C,c<d)
    (H : ∀ x : Fin (d*N), x.val%d∈C → fsLKey D d K N x.val<fsLKey D d K N v.val) :
    K*C.card+1≤rankCount (fsLRank D d K N) (edge (d*K) i) v+1 := by
  have h : fsResidueSet d K N i C ⊆ (edge (d*K) i).filter (fun x=>fsLRank D d K N x.val<fsLRank D d K N v.val) := by
    intro x hx
    obtain ⟨he,hc'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨he,(fsKeyRank_lt_iff x v).mpr (H x hc')⟩
  have he := card_le_card h
  rw [fsResidueSet_card hN hKN hc i C hC] at he
  change K*C.card≤rankCount (fsLRank D d K N) (edge (d*K) i) v at he
  omega

theorem fsLarge_rank_upper_residues {D : FSLargeOrderData} {d K N : ℕ} (hd : 0<d) (hN : 0<N) (hKN : K<N)
    (hc : Nat.Coprime K N) (hg : ∀ c<d,D.group c<d*N) (hn : d*K+2≤d*N)
    (i v : Fin (d*N)) (hv : v∈edge (d*K) i) (C : Finset ℕ) (hC : ∀ c∈C,c<d)
    (H : ∀ x : Fin (d*N), x.val%d∈C → fsLKey D d K N v.val<fsLKey D d K N x.val) :
    rankCount (fsLRank D d K N) (edge (d*K) i) v+1+K*C.card≤d*K := by
  let P := fsLRank D d K N
  have hP := fsLRank_order hd hN hc hg
  have h : fsResidueSet d K N i C ⊆ (edge (d*K) i).filter (fun x=>reverseRank (d*N) P x.val<reverseRank (d*N) P v.val) := by
    intro x hx
    obtain ⟨he,hc'⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨he,?_⟩
    have hp : P v.val<P x.val := (fsKeyRank_lt_iff v x).mpr (H x hc')
    have hxB := (hP.1 x).2
    have hvB := (hP.1 v).2
    change P x.val≤d*N at hxB
    change P v.val≤d*N at hvB
    unfold reverseRank
    omega
  have he := card_le_card h
  rw [fsResidueSet_card hN hKN hc i C hC] at he
  change K*C.card≤rankCount (reverseRank (d*N) P) (edge (d*K) i) v at he
  have hsum := rankCount_reverse hn hP i v hv
  change rankCount P (edge (d*K) i) v+1+K*C.card≤d*K
  change rankCount (reverseRank (d*N) P) (edge (d*K) i) v+rankCount P (edge (d*K) i) v+1=d*K at hsum
  omega

theorem fsLarge_g1_piece (P : FSLargePlan) {K N v : ℕ} (h : v%P.d<P.g1) :
    fsLPiece (P.orderData K N) P.d K N v=1 := by
  have hg : fsLGroup (P.orderData K N) P.d v=0 := by
    change P.group (v%P.d)=0
    simp [FSLargePlan.group,h]
  exact fsLarge_piece_giant P hg (by decide)

theorem fsLarge_g2_piece (P : FSLargePlan) {K N v : ℕ} (h1 : P.g1≤v%P.d) (h2 : v%P.d<P.g1+P.g2) :
    fsLPiece (P.orderData K N) P.d K N v=6 := by
  have hg : fsLGroup (P.orderData K N) P.d v=1 := by
    change P.group (v%P.d)=1
    simp [FSLargePlan.group,not_lt_of_ge h1,h2]
  exact fsLarge_piece_giant P hg (by decide)

theorem fsLarge_g3_piece (P : FSLargePlan) {K N v : ℕ} (h1 : P.g1+P.g2≤v%P.d) (h2 : v%P.d<P.gsum) :
    fsLPiece (P.orderData K N) P.d K N v=10 := by
  have hg : fsLGroup (P.orderData K N) P.d v=2 := by
    change P.group (v%P.d)=2
    simp [FSLargePlan.group,not_lt_of_ge h1,show ¬ v%P.d<P.g1 by omega,h2]
  exact fsLarge_piece_giant P hg (by decide)

theorem fsLarge_band_lower (P : FSLargePlan) {K N : ℕ} (ht : 2≤P.t) (hK : 2≤K) (hKN : K<N)
    (hc : Nat.Coprime K N) (hn : P.d*K+2≤P.d*N) (i v : Fin (P.d*N)) (hv : v∈edge (P.d*K) i)
    (hp1 : 2≤fsLPiece (P.orderData K N) P.d K N v.val) (hp2 : fsLPiece (P.orderData K N) P.d K N v.val≤5) :
    K*P.g1+1≤rankCount (P.ranks K N) (edge (P.d*K) i) v+1 ∧
      rankCount (P.ranks K N) (edge (P.d*K) i) v+1+K*(P.g2+P.g3)≤P.d*K := by
  let D := P.orderData K N
  change _≤fsLPiece D P.d K N v.val at hp1
  change fsLPiece D P.d K N v.val≤_ at hp2
  have hd : 0<P.d := by have := fsLarge_d_ge P ht;omega
  have hN : 0<N := by omega
  have hg (c : ℕ) (hc' : c<P.d) : D.group c<P.d*N := fsLarge_group_bound P ht (by omega) hc'
  have hg1 : P.g1≤P.d := by unfold FSLargePlan.d FSLargePlan.gsum;omega
  have hgsum : P.gsum≤P.d := by unfold FSLargePlan.d;omega
  constructor
  · have H : K*(range P.g1).card+1 ≤ rankCount (P.ranks K N) (edge (P.d*K) i) v+1 := by
      apply fsLarge_rank_lower_residues hN hKN hc i v (range P.g1) (fun c hm=>by have := mem_range.mp hm;omega)
      intro x hx
      apply (fsLKey_lt_iff hd hN hg).mpr
      left
      rw [fsLarge_g1_piece P (mem_range.mp hx)]
      exact hp1
    rwa [card_range] at H
  · have H : rankCount (P.ranks K N) (edge (P.d*K) i) v+1+K*(Ico P.g1 P.gsum).card≤P.d*K := by
      apply fsLarge_rank_upper_residues hd hN hKN hc hg hn i v hv (Ico P.g1 P.gsum)
        (fun c hm=>by have := (mem_Ico.mp hm).2;omega)
      intro x hx
      apply (fsLKey_lt_iff hd hN hg).mpr
      left
      obtain ⟨h1,h2⟩ := mem_Ico.mp hx
      by_cases h : x.val%P.d<P.g1+P.g2
      · rw [fsLarge_g2_piece P h1 h]
        omega
      · rw [fsLarge_g3_piece P (by omega) h2]
        omega
    rw [Nat.card_Ico,show P.gsum-P.g1=P.g2+P.g3 by unfold FSLargePlan.gsum;omega] at H
    exact H

theorem fsLarge_band_upper (P : FSLargePlan) {K N : ℕ} (ht : 2≤P.t) (hK : 2≤K) (hKN : K<N)
    (hc : Nat.Coprime K N) (hn : P.d*K+2≤P.d*N) (i v : Fin (P.d*N)) (hv : v∈edge (P.d*K) i)
    (hp1 : 7≤fsLPiece (P.orderData K N) P.d K N v.val) (hp2 : fsLPiece (P.orderData K N) P.d K N v.val≤9) :
    K*(P.g1+P.g2)+1≤rankCount (P.ranks K N) (edge (P.d*K) i) v+1 ∧
      rankCount (P.ranks K N) (edge (P.d*K) i) v+1+K*P.g3≤P.d*K := by
  let D := P.orderData K N
  change _≤fsLPiece D P.d K N v.val at hp1
  change fsLPiece D P.d K N v.val≤_ at hp2
  have hd : 0<P.d := by have := fsLarge_d_ge P ht;omega
  have hN : 0<N := by omega
  have hg (c : ℕ) (hc' : c<P.d) : D.group c<P.d*N := fsLarge_group_bound P ht (by omega) hc'
  have hgsum : P.gsum≤P.d := by unfold FSLargePlan.d;omega
  have hg1g2 : P.g1+P.g2≤P.gsum := by unfold FSLargePlan.gsum;omega
  constructor
  · have H : K*(range (P.g1+P.g2)).card+1 ≤ rankCount (P.ranks K N) (edge (P.d*K) i) v+1 := by
      apply fsLarge_rank_lower_residues hN hKN hc i v (range (P.g1+P.g2)) (fun c hm=>by have := mem_range.mp hm;omega)
      intro x hx
      apply (fsLKey_lt_iff hd hN hg).mpr
      left
      by_cases h : x.val%P.d<P.g1
      · rw [fsLarge_g1_piece P h];omega
      · rw [fsLarge_g2_piece P (by omega) (mem_range.mp hx)];omega
    rwa [card_range] at H
  · have H : rankCount (P.ranks K N) (edge (P.d*K) i) v+1+K*(Ico (P.g1+P.g2) P.gsum).card≤P.d*K := by
      apply fsLarge_rank_upper_residues hd hN hKN hc hg hn i v hv (Ico (P.g1+P.g2) P.gsum)
        (fun c hm=>by have := (mem_Ico.mp hm).2;omega)
      intro x hx
      apply (fsLKey_lt_iff hd hN hg).mpr
      left
      rw [fsLarge_g3_piece P (mem_Ico.mp hx).1 (mem_Ico.mp hx).2]
      omega
    rw [Nat.card_Ico,show P.gsum-(P.g1+P.g2)=P.g3 by unfold FSLargePlan.gsum;omega] at H
    exact H

end LSZTightCycles.GeneralCycle
