module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeClose
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeCompOut
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeExtremeComp
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open Finset

def fsLargeNeighborhood (P : FSLargePlan) (K W target : ℕ) (S G : Finset ℕ) : Prop :=
  ∀ x,1≤x → x≤P.d*K → x≤target+W → target≤x+W → x∈G ∧ x∉S

def fsLargeGap (P : FSLargePlan) (K W : ℕ) : Prop :=
  K*((2*P.t+2)*(2*P.L+1)+4*P.t+10)<W/10

theorem fsLarge_low_good (P : FSLargePlan) {K W j u z1 z2 x : ℕ} (hK : 2≤K)
    (hz1 : z1<K) (hz2 : z2<K) (hT : fsLargeTargetEquations P K j u z1 z2)
    (hgap : fsLargeGap P K W) (S G : Finset ℕ)
    (hGj : fsLargeNeighborhood P K W j S G) (hGu : fsLargeNeighborhood P K W u S G)
    (hx1 : 1≤x) (hx2 : x≤P.d*K)
    (hl : K*P.g1+1≤x) (hu : x+K*(P.g2+P.g3)≤P.d*K) : x∈G ∧ x∉S := by
  have H := fsLarge_close_lower P hK hz1 hz2 hT hgap hl hu
  dsimp only at H
  cases hR : P.reversed
  · simp only [hR,Bool.false_eq_true,ite_false] at H
    exact hGj x hx1 hx2 H.1 H.2
  · simp only [hR,ite_true] at H
    exact hGu x hx1 hx2 H.1 H.2

theorem fsLarge_high_good (P : FSLargePlan) {K W j u z1 z2 x : ℕ} (hK : 2≤K)
    (hz1 : z1<K) (hz2 : z2<K) (hT : fsLargeTargetEquations P K j u z1 z2)
    (hgap : fsLargeGap P K W) (S G : Finset ℕ)
    (hGj : fsLargeNeighborhood P K W j S G) (hGu : fsLargeNeighborhood P K W u S G)
    (hx1 : 1≤x) (hx2 : x≤P.d*K)
    (hl : K*(P.g1+P.g2)+1≤x) (hu : x+K*P.g3≤P.d*K) : x∈G ∧ x∉S := by
  have H := fsLarge_close_upper P hK hz1 hz2 hT hgap hl hu
  dsimp only at H
  cases hR : P.reversed
  · simp only [hR,Bool.false_eq_true,ite_false] at H
    exact hGu x hx1 hx2 H.1 H.2
  · simp only [hR,ite_true] at H
    exact hGj x hx1 hx2 H.1 H.2

theorem fsLarge_rank_good (P : FSLargePlan) {K N W j u z1 z2 : ℕ} (ht : 2≤P.t)
    (hK : 2≤K) (hKN : K<N) (hc : Nat.Coprime K N) (hn : P.d*K+2≤P.d*N)
    (hz1 : z1<K) (hz2 : z2<K) (hT : fsLargeTargetEquations P K j u z1 z2)
    (hgap : fsLargeGap P K W) (S G : Finset ℕ)
    (hGj : fsLargeNeighborhood P K W j S G) (hGu : fsLargeNeighborhood P K W u S G)
    (i v : Fin (P.d*N)) (hv : v∈edge (P.d*K) i)
    (hp : (2≤fsLPiece (P.orderData K N) P.d K N v.val ∧ fsLPiece (P.orderData K N) P.d K N v.val≤5) ∨
        (7≤fsLPiece (P.orderData K N) P.d K N v.val ∧ fsLPiece (P.orderData K N) P.d K N v.val≤9)) :
    let x:=rankCount (P.ranks K N) (edge (P.d*K) i) v+1
    x∈G ∧ x∉S := by
  have h := rankCount_lt hn (P.ranks K N) i v hv
  dsimp only
  rcases hp with ⟨hl,hu⟩|⟨hl,hu⟩
  · have H := fsLarge_band_lower P ht hK hKN hc hn i v hv hl hu
    exact fsLarge_low_good P hK hz1 hz2 hT hgap S G hGj hGu (by omega) (by omega) H.1 H.2
  · have H := fsLarge_band_upper P ht hK hKN hc hn i v hv hl hu
    exact fsLarge_high_good P hK hz1 hz2 hT hgap S G hGj hGu (by omega) (by omega) H.1 H.2

theorem fsLarge_comp_safe (P : FSLargePlan) {K N W j u z1 z2 lo a : ℕ}
    (ht : 2≤P.t) (hL : 0<P.L) (hK : 2≤K) (hKN : K<N) (hNK : N<2*K) (hc : Nat.Coprime K N)
    (hk : 3≤P.d*K) (hn : P.d*K+2≤P.d*N)
    (hz1 : z1<K) (hz2 : z2<K) (hT : fsLargeTargetEquations P K j u z1 z2)
    (hgap : fsLargeGap P K W) (S G tiny : Finset ℕ)
    (hGj : fsLargeNeighborhood P K W j S G) (hGu : fsLargeNeighborhood P K W u S G)
    (htiny : ∀ s,P.t/2 ≤ s → s<3*P.t/2 → P.d*K-s∉tiny ∧ 1+s∉tiny)
    (hlo : lo=0 ∨ lo=P.t) (ha : a<P.t) (i : Fin (P.d*N))
    (hi : i.val=P.d*(if a<P.t/2 then 2*(N-K) else N-K)+P.activeClass (lo+a)) :
    (rankPair (P.d*K) (P.ranks K N) i).1∈G ∧ (rankPair (P.d*K) (P.ranks K N) i).2∉tiny := by
  have hp := fsLarge_comp_out_piece P ht hK hKN hNK hc hlo ha i hi
  have hs := fsLarge_comp_extreme_rank P ht hL hK hKN hNK hc hlo ha i hi
  let s := if a<P.t/2 then P.t+a else a
  change (rankPair (P.d*K) (P.ranks K N) i).2=if lo=0 then P.d*K-s else 1+s at hs
  have hslo : P.t/2 ≤ s := by dsimp [s];split_ifs <;> omega
  have hshi : s<3*P.t/2 := by dsimp [s];split_ifs <;> omega
  constructor
  · change rankCount (P.ranks K N) (edge (P.d*K) i) i+1∈G
    apply (fsLarge_rank_good P ht hK hKN hc hn hz1 hz2 hT hgap S G hGj hGu i i (current_mem hk hn i) ?_).1
    rw [hp]
    split_ifs <;> omega
  · rw [hs]
    obtain ⟨H1,H2⟩ := htiny s hslo hshi
    split_ifs <;> assumption

end LSZTightCycles.GeneralCycle
