module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeWrap
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargePieceCounts
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeRow0Extreme
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeBands
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open Finset

theorem fsLarge_giant_piece_same (P : FSLargePlan) {K N : ℕ} (ht : 2≤P.t)
    (hKN : K<N) (i : Fin (P.d*N))
    (hG : fsLGroup (P.orderData K N) P.d i.val<3) :
    fsLPiece (P.orderData K N) P.d K N i.val=
      fsLPiece (P.orderData K N) P.d K N (incoming (P.d*K) i).val := by
  have hd : 0<P.d := by have H := fsLarge_d_ge P ht;omega
  have g : fsLGroup (P.orderData K N) P.d (incoming (P.d*K) i).val =
      fsLGroup (P.orderData K N) P.d i.val := fsLGroup_step hd (by omega)
  rw [fsLarge_piece_giant P rfl hG,fsLarge_piece_giant P g hG]

theorem fsLarge_giant_nonwrap_diagonal (P : FSLargePlan) {K N : ℕ} (ht : 2≤P.t)
    (hK : 2≤K) (hKN : K<N) (hc : Nat.Coprime K N)
    (hk : 3≤P.d*K) (hn : P.d*K+2≤P.d*N)
    (i : Fin (P.d*N))
    (hG : fsLGroup (P.orderData K N) P.d i.val<3)
    (hrow : i.val/P.d≠0) :
    (rankPair (P.d*K) (P.ranks K N) i).1=(rankPair (P.d*K) (P.ranks K N) i).2 := by
  have hd : 0<P.d := by have H := fsLarge_d_ge P ht;omega
  have hq : i.val/P.d<N := (Nat.div_lt_iff_lt_mul hd).mpr (by simpa only [Nat.mul_comm N P.d] using i.isLt)
  apply fsL_diagonal_same_piece hd (by omega) hKN hc hk hn
    (fun c h => fsLarge_group_bound P ht (by omega) h)
  · have H := fsLevel_bound (K:=K) (N:=N) (phase:=0) (q:=i.val/P.d) (by omega)
    have H' := fsLevel_at_wrap (K:=K) (N:=N) (phase:=0) (by omega) hc (by omega) hq
    unfold fsLLevel
    change fsLevel K N (P.phase K N (fsLGroup (P.orderData K N) P.d i.val)) (i.val/P.d)+1<N
    rw [FSLargePlan.phase,ite_eq_left (by omega : fsLGroup (P.orderData K N) P.d i.val<7)]
    omega
  · exact fsLarge_giant_piece_same P ht hKN i hG

theorem fsLarge_giant_wrap_extrema (P : FSLargePlan) {K N g : ℕ} (ht : 2≤P.t)
    (hK : 2≤K) (hKN : K<N) (hc : Nat.Coprime K N)
    (hk : 3≤P.d*K) (hn : P.d*K+2≤P.d*N)
    (i : Fin (P.d*N)) (hi : i.val<P.d)
    (hG : fsLGroup (P.orderData K N) P.d i.val=g) (hg : g<3) :
    let p:=rankPair (P.d*K) (P.ranks K N) i
    let a:=if g=0 then 1 else if g=1 then 6 else 10
    p.1+(fsUpperPiece (P.orderData K N) P.d K N (edge (P.d*K) i) a).card=P.d*K ∧
    p.2=(fsLowerPiece (P.orderData K N) P.d K N (edge (P.d*K) (next i)) a).card+1 := by
  let D := P.orderData K N
  let v := incoming (P.d*K) i
  have hd : 0<P.d := by have H := fsLarge_d_ge P ht;omega
  have hgv : fsLGroup D P.d v.val=g := (fsLGroup_step hd (by omega : 0<N)).trans hG
  have hpi := fsLarge_piece_giant P hG hg
  have hpv := fsLarge_piece_giant P hgv hg
  have hw : fsLLevel D P.d K N i.val=N-1 := by
    unfold fsLLevel
    change fsLevel K N (P.phase K N (fsLGroup D P.d i.val)) (i.val/P.d)=_
    rw [hG,FSLargePlan.phase,ite_eq_left (by omega),Nat.div_eq_of_lt hi,fsLevel_phase (by omega)]
  have hout (x : Fin (P.d*N)) (hx : fsLPiece D P.d K N x.val=fsLPiece D P.d K N i.val) :
      fsLGroup D P.d x.val=fsLGroup D P.d i.val :=
    fsLarge_same_piece_group P hx (by rw [hx,hpi];split_ifs <;> omega)
  have hin (x : Fin (P.d*N)) (hx : fsLPiece D P.d K N x.val=fsLPiece D P.d K N v.val) :
      fsLGroup D P.d x.val=fsLGroup D P.d i.val :=
    (fsLarge_same_piece_group P hx (by rw [hx,hpv];split_ifs <;> omega)).trans (hgv.trans hG.symm)
  have H := fsLarge_wrap_piece_extrema hd hKN hc hk hn
    (fun c h => fsLarge_group_bound P ht (by omega) h) i hw hout hin
  dsimp only at H ⊢
  have hf : D.reflect (fsLGroup D P.d i.val)=false := by
    rw [hG]; change P.reflection g=false
    simp [FSLargePlan.reflection,show g≠4 by omega]
  rw [hf] at H
  simp only [Bool.false_eq_true,ite_false] at H
  rw [hpi,hpv] at H
  exact H

end LSZTightCycles.GeneralCycle
