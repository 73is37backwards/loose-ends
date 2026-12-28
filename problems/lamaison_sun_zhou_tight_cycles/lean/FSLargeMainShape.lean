module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeWrap
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargePieceCounts
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open Finset

theorem fsLarge_main_piece_bound (P : FSLargePlan) {K N v : ℕ} : fsLPiece (P.orderData K N) P.d K N v≤11 := by
  change P.piece N _ _≤11
  unfold FSLargePlan.piece
  split_ifs <;> omega

theorem fsLarge_main_H_shape (P : FSLargePlan) {K N a : ℕ} (ht : 2≤P.t)
    (hK : 2≤K) (hKN : K<N) (hc : Nat.Coprime K N) (hk : 3≤P.d*K) (hn : P.d*K+2≤P.d*N)
    (ha : a<P.t) (i : Fin (P.d*N)) (hi : i.val=P.activeClass a) :
    let p:=rankPair (P.d*K) (P.ranks K N) i
    p.1=P.d*K ∧ p.2=(fsLowerPiece (P.orderData K N) P.d K N (edge (P.d*K) (next i))
      (if P.reversed then 8 else 3)).card+1 := by
  let D := P.orderData K N
  let j := incoming (P.d*K) i
  have hd : 0<P.d := by have := fsLarge_d_ge P ht;omega
  have hN : 3≤N := by omega
  have hi' : i.val<P.d := by rw [hi];exact fsLarge_active_bound P (by omega)
  have hic : i.val%P.d=P.activeClass a := by rw [Nat.mod_eq_of_lt hi',hi]
  have gi : fsLGroup D P.d i.val=3 := by
    change P.group (i.val%P.d)=3
    rw [hic,fsLarge_group_active,ite_eq_left ha]
  have gj : fsLGroup D P.d j.val=3 := by
    change fsLGroup D P.d ((i.val+P.d*K)%(P.d*N))=3
    rw [fsLGroup_step hd (by omega),gi]
  have hw : fsLLevel D P.d K N i.val=N-1 := by
    unfold fsLLevel
    rw [gi,Nat.div_eq_of_lt hi']
    change fsLevel K N (P.phase K N 3) 0=N-1
    exact fsLevel_phase (by omega)
  have lj : fsLLevel D P.d K N j.val=0 := by
    change fsLLevel D P.d K N ((i.val+P.d*K)%(P.d*N))=0
    rw [fsLLevel_step hd (by omega) hc,hw,show N-1+1=N by omega,Nat.mod_self]
  have pi : fsLPiece D P.d K N i.val=11 := by
    rw [fsLarge_piece_H P ht hN gi,hw]
    simp
  have pj : fsLPiece D P.d K N j.val=if P.reversed then 8 else 3 := by
    rw [fsLarge_piece_H P ht hN gj,lj]
    have h1 : (0:ℕ)≠N-1 := by omega
    have h2 : (0:ℕ)≠N-2 := by omega
    simp [h1,h2]
  have hg (c : ℕ) (hc' : c<P.d) : D.group c<P.d*N := fsLarge_group_bound P ht hN hc'
  have H := fsLarge_wrap_piece_extrema (D:=D) hd hKN hc hk hn hg i hw
    (fun x hx=>fsLarge_same_piece_group P hx (by rw [hx,pi];decide))
    (fun x hx=>(fsLarge_same_piece_group P hx (by rw [hx,pj];split_ifs <;> decide)).trans (gj.trans gi.symm))
  have hr : D.reflect (fsLGroup D P.d i.val)=false := by rw [gi];rfl
  dsimp only at H ⊢
  rw [hr] at H
  simp only [Bool.false_eq_true,ite_false] at H
  rw [pi] at H
  have Hempty : fsUpperPiece D P.d K N (edge (P.d*K) i) 11=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x h
    have hx := (mem_filter.mp h).2
    exact (not_lt_of_ge (fsLarge_main_piece_bound P (K:=K) (N:=N) (v:=x.val))) hx
  rw [Hempty,card_empty,Nat.add_zero] at H
  change (rankPair (P.d*K) (P.ranks K N) i).1=P.d*K ∧ _
  refine ⟨H.1,?_⟩
  change _=(fsLowerPiece D P.d K N (edge (P.d*K) (next i)) (if P.reversed then 8 else 3)).card+1
  have J := H.2
  change _=(fsLowerPiece D P.d K N (edge (P.d*K) (next i)) (fsLPiece D P.d K N j.val)).card+1 at J
  rwa [pj] at J

theorem fsLarge_main_B_shape (P : FSLargePlan) {K N a : ℕ} (ht : 2≤P.t)
    (hK : 2≤K) (hKN : K<N) (hc : Nat.Coprime K N) (hk : 3≤P.d*K) (hn : P.d*K+2≤P.d*N)
    (ha : a<P.t) (i : Fin (P.d*N)) (hi : i.val=P.activeClass (P.t+a)) :
    let p:=rankPair (P.d*K) (P.ranks K N) i
    p.1=1 ∧ p.2+(fsUpperPiece (P.orderData K N) P.d K N (edge (P.d*K) (next i))
      (if P.reversed then 3 else 8)).card=P.d*K := by
  let D := P.orderData K N
  let j := incoming (P.d*K) i
  have hd : 0<P.d := by have := fsLarge_d_ge P ht;omega
  have hN : 3≤N := by omega
  have hi' : i.val<P.d := by rw [hi];exact fsLarge_active_bound P (by omega)
  have hic : i.val%P.d=P.activeClass (P.t+a) := by rw [Nat.mod_eq_of_lt hi',hi]
  have gi : fsLGroup D P.d i.val=4 := by
    change P.group (i.val%P.d)=4
    rw [hic,fsLarge_group_active,ite_eq_right (by omega : ¬P.t+a<P.t),ite_eq_left (by omega : P.t+a<2*P.t)]
  have gj : fsLGroup D P.d j.val=4 := by
    change fsLGroup D P.d ((i.val+P.d*K)%(P.d*N))=4
    rw [fsLGroup_step hd (by omega),gi]
  have hw : fsLLevel D P.d K N i.val=N-1 := by
    unfold fsLLevel
    rw [gi,Nat.div_eq_of_lt hi']
    change fsLevel K N (P.phase K N 4) 0=N-1
    exact fsLevel_phase (by omega)
  have lj : fsLLevel D P.d K N j.val=0 := by
    change fsLLevel D P.d K N ((i.val+P.d*K)%(P.d*N))=0
    rw [fsLLevel_step hd (by omega) hc,hw,show N-1+1=N by omega,Nat.mod_self]
  have pi : fsLPiece D P.d K N i.val=0 := by
    rw [fsLarge_piece_B P ht hN gi,hw]
    simp
  have pj : fsLPiece D P.d K N j.val=if P.reversed then 3 else 8 := by
    rw [fsLarge_piece_B P ht hN gj,lj]
    have h1 : (0:ℕ)≠N-1 := by omega
    have h2 : (0:ℕ)≠N-2 := by omega
    simp [h1,h2]
  have hg (c : ℕ) (hc' : c<P.d) : D.group c<P.d*N := fsLarge_group_bound P ht hN hc'
  have H := fsLarge_wrap_piece_extrema (D:=D) hd hKN hc hk hn hg i hw
    (fun x hx=>fsLarge_same_piece_group P hx (by rw [hx,pi];decide))
    (fun x hx=>(fsLarge_same_piece_group P hx (by rw [hx,pj];split_ifs <;> decide)).trans (gj.trans gi.symm))
  have hr : D.reflect (fsLGroup D P.d i.val)=true := by rw [gi];rfl
  dsimp only at H ⊢
  rw [hr] at H
  simp only [ite_true] at H
  rw [pi] at H
  have Hempty : fsLowerPiece D P.d K N (edge (P.d*K) i) 0=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x h
    exact (Nat.not_lt_zero _) (mem_filter.mp h).2
  rw [Hempty,card_empty,Nat.zero_add] at H
  refine ⟨H.1,?_⟩
  change _+(fsUpperPiece D P.d K N (edge (P.d*K) (next i)) (if P.reversed then 3 else 8)).card=P.d*K
  have J := H.2
  change _+(fsUpperPiece D P.d K N (edge (P.d*K) (next i)) (fsLPiece D P.d K N j.val)).card=P.d*K at J
  rwa [pj] at J

end LSZTightCycles.GeneralCycle
