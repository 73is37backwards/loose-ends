module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeGood
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSFamilyAssembly
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeTargetsAvoid
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeDiv
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeCuts
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSScaleChoice
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open Finset LSZTightCycles.ShortCycle

/-- Seven bounded integer parameters determine the complete real order before
any palette data is known. Invalid parameter choices are discarded by the
actual-order filter in `fsFamily_fromMap`. -/
def fsLargeParamPlan (b : ℕ) {n : ℕ} (p : Fin 7→Fin n) : FSLargePlan where
  t := (p 0).val
  L := fsL b
  g1 := (p 1).val
  g2 := (p 2).val
  g3 := (p 3).val
  cut1 := (p 4).val
  cut2 := (p 5).val
  reversed := decide ((p 6).val=1)

theorem fsLarge_neutral_band (P : FSLargePlan) {K N v : ℕ} (ht : 2≤P.t)
    (hg : 5≤fsLGroup (P.orderData K N) P.d v) :
    (2≤fsLPiece (P.orderData K N) P.d K N v ∧ fsLPiece (P.orderData K N) P.d K N v≤5) ∨
    (7≤fsLPiece (P.orderData K N) P.d K N v ∧ fsLPiece (P.orderData K N) P.d K N v≤9) := by
  let D := P.orderData K N
  by_cases h5 : fsLGroup D P.d v=5
  · rw [fsLarge_piece_M P ht h5 (Or.inl rfl)]
    simp only [ite_true]
    split_ifs <;> omega
  · by_cases h6 : fsLGroup D P.d v=6
    · rw [fsLarge_piece_M P ht h6 (Or.inr rfl)]
      simp only [show (6:ℕ)≠5 by decide,ite_false]
      split_ifs <;> omega
    · change 5≤fsLGroup D P.d v at hg
      rw [fsLarge_piece_aux (K:=K) (N:=N) (v:=v) P (by change 7≤fsLGroup D P.d v;omega)]
      omega

theorem fsLarge_neutral_good (P : FSLargePlan) {K N W j u z1 z2 : ℕ} (ht : 2≤P.t)
    (hK : 2≤K) (hKN : K<N) (hc : Nat.Coprime K N) (hk : 3≤P.d*K) (hn : P.d*K+2≤P.d*N)
    (hz1 : z1<K) (hz2 : z2<K) (hT : fsLargeTargetEquations P K j u z1 z2)
    (hgap : fsLargeGap P K W) (S G : Finset ℕ)
    (hGj : fsLargeNeighborhood P K W j S G) (hGu : fsLargeNeighborhood P K W u S G)
    (i : Fin (P.d*N)) (hg : 5≤fsLGroup (P.orderData K N) P.d i.val) :
    (rankPair (P.d*K) (P.ranks K N) i).1∉S ∧ (rankPair (P.d*K) (P.ranks K N) i).2∉S := by
  let v := incoming (P.d*K) i
  have hd : 0<P.d := by have := fsLarge_d_ge P ht;omega
  have he : fsLGroup (P.orderData K N) P.d v.val=fsLGroup (P.orderData K N) P.d i.val := by
    change fsLGroup (P.orderData K N) P.d ((i.val+P.d*K)%(P.d*N))=_
    exact fsLGroup_step hd (by omega)
  have hg' : 5≤fsLGroup (P.orderData K N) P.d v.val := by rw [he];exact hg
  exact ⟨(fsLarge_rank_good P ht hK hKN hc hn hz1 hz2 hT hgap S G hGj hGu i i (current_mem hk hn i)
      (fsLarge_neutral_band P ht hg)).2,
    (fsLarge_rank_good P ht hK hKN hc hn hz1 hz2 hT hgap S G hGj hGu (next i) v (incoming_mem hk hn i)
      (fsLarge_neutral_band P ht hg')).2⟩

/-- Actual finite tape family for the large-gcd short-length regime. -/
noncomputable def fsLargeFamily (b d K N : ℕ) (hs : fsSlab b (d*K)) (hd : fsM b≤d)
    (hK : 2≤K) (hKN : K<N) (hNK : N<2*K) (hc : Nat.Coprime K N) : FullTapeFamily b (d*N) (d*K) := by
  let F : (Fin 7→Fin (d*N))→ℕ→ℕ := fun p=>(fsLargeParamPlan b p).ranks K N
  have hd0 : 0<d := by
    have H : 0<fsM b := by unfold fsM;positivity
    omega
  have hN0 : 0<N := by omega
  have hk0 : 1≤d*K := by
    have H : 0<d*K := by positivity
    omega
  have hnK : d*N≤2*(d*K) := by
    have H := Nat.mul_le_mul_left d (show N≤2*K by omega)
    rw [←mul_assoc,mul_comm d 2] at H
    rwa [Nat.mul_assoc] at H
  apply fsFamily_fromMap b (d*N) (d*K) 7 F (by decide) hnK hk0
  intro S G tiny hS hG htiny
  obtain ⟨B,hB,hcover⟩ := fs_large_targets_avoid hs S G hS hG
  obtain ⟨t,ht,heven,htmax,hS1,hS2,htiny'⟩ := fs_scale_choice hs S tiny hS htiny
  refine ⟨B,hB,?_⟩
  intro j u hj0 hj1 hu0 hu1 hnot
  obtain ⟨hjlo,hjhi,hulo,huhi,hsep,hGj,hGu⟩ := hcover j u hj0 hj1 hu0 hu1 hnot
  have hgap := fs_large_gap_exact hs hd (rfl : d*K=d*K) hK htmax
  obtain ⟨g1,g2,g3,z1,z2,hg1,hg2,hg3,hdsum,hz1,hz2,heq⟩ :=
    fs_large_divisions d K (d*K) (fsW b) t (fsL b) j u rfl hK hjlo hjhi hulo huhi hsep hgap
  obtain ⟨cut1,hcut1,hcut1c⟩ := fs_level_cut_exists hKN hc (Nat.le_of_lt hz1)
  obtain ⟨cut2,hcut2,hcut2c⟩ := fs_level_suffix_cut_exists hKN hc (Nat.le_of_lt hz2)
  let P : FSLargePlan := ⟨t,fsL b,g1,g2,g3,cut1,cut2,decide (u<j)⟩
  have hPd : P.d=d := by
    change g1+g2+g3+(2*t+2)*(2*fsL b+1)=d
    exact hdsum
  have Hlarge : 6≤d := by rw [←hPd];exact fsLarge_d_ge P ht
  have hk : 3≤P.d*K := by
    rw [hPd]
    have := Nat.mul_le_mul_left d hK
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_zero] at this
    omega
  have hn : P.d*K+2≤P.d*N := by
    rw [hPd]
    have H := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hKN)
    rw [Nat.mul_succ] at H
    omega
  have hT : fsLargeTargetEquations P K j u z1 z2 := by
    unfold fsLargeTargetEquations
    have hrev : P.reversed=decide (u<j) := rfl
    rw [hrev,hPd]
    by_cases h : j<u
    · have h' : ¬u<j := by omega
      simp only [h',decide_false,Bool.false_eq_true,ite_false]
      rw [ite_eq_left h] at heq
      exact heq
    · have h' : u<j := by omega
      simp only [h',decide_true,ite_true]
      rw [ite_eq_right h] at heq
      exact heq
  have hL : 0<P.L := by change 0<fsL b;unfold fsL fsH;omega
  have hGapP : fsLargeGap P K (fsW b) := hgap
  have hGjP : fsLargeNeighborhood P K (fsW b) j S G := by unfold fsLargeNeighborhood;rw [hPd];exact hGj
  have hGuP : fsLargeNeighborhood P K (fsW b) u S G := by unfold fsLargeNeighborhood;rw [hPd];exact hGu
  have hpGood := fsLarge_plan_good P ht hL hK hKN hNK hc hk hn hcut1 hcut2 hz1 hz2 hcut1c hcut2c hT hGapP
    (by omega : 2≤j) (by rwa [hPd]) S G tiny hGjP hGuP hS1 (by rwa [hPd]) (by rw [hPd];exact htiny')
    (fsLarge_neutral_good P ht hK hKN hc hk hn hz1 hz2 hT hGapP S G hGjP hGuP)
  have hpRank := fsLarge_rank_order P ht (K:=K) (N:=N) (by omega) hc
  have htn : t<d*N := by
    have H := fs_large_t_small hs htmax
    have H' := Nat.mul_le_mul_left d (Nat.le_of_lt hKN)
    omega
  have hg1n : g1<d*N := by
    have H := Nat.le_mul_of_pos_right d hN0
    omega
  have hg2n : g2<d*N := by
    have H := Nat.le_mul_of_pos_right d hN0
    omega
  have hg3n : g3<d*N := by
    have H := Nat.le_mul_of_pos_right d hN0
    omega
  have hNn : N<d*N := by
    have H := Nat.mul_le_mul_right N (show 2≤d by omega)
    rw [Nat.succ_mul,Nat.succ_mul,Nat.zero_mul,Nat.zero_add] at H
    omega
  have hcut1n : cut1<d*N := by omega
  have hcut2n : cut2<d*N := by omega
  let p : Fin 7→Fin (d*N) := ![⟨t,htn⟩,⟨g1,hg1n⟩,⟨g2,hg2n⟩,⟨g3,hg3n⟩,
    ⟨cut1,hcut1n⟩,⟨cut2,hcut2n⟩,⟨if u<j then 1 else 0,by split_ifs <;> omega⟩]
  have hp : fsLargeParamPlan b p=P := by
    unfold fsLargeParamPlan
    dsimp [p,P]
    by_cases H : u<j <;> simp [H]
  refine ⟨p,?_ ,?_⟩
  · change RankOrder (d*N) ((fsLargeParamPlan b p).ranks K N)
    rw [hp,←hPd]
    exact hpRank
  · change fsGoodTape (d*K) (fsL b) S G tiny j u (tape (d*N) (d*K) ((fsLargeParamPlan b p).ranks K N))
    rw [hp,←hPd]
    exact hpGood

end LSZTightCycles.GeneralCycle
