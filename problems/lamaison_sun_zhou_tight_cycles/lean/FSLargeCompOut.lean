module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeExtremeComp
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open Finset LSZTightCycles.ShortCycle

theorem fsLarge_comp_out_piece (P : FSLargePlan) {K N lo a : ℕ}
    (ht : 2≤P.t) (hK : 2≤K) (hKN : K<N) (hNK : N<2*K)
    (hc : Nat.Coprime K N) (hlo : lo=0 ∨ lo=P.t) (ha : a<P.t)
    (i : Fin (P.d*N))
    (hi : i.val=P.d*(if a<P.t/2 then 2*(N-K) else N-K)+P.activeClass (lo+a)) :
    fsLPiece (P.orderData K N) P.d K N i.val =
      if lo=0 then (if P.reversed then 8 else 3) else (if P.reversed then 3 else 8) := by
  let D := P.orderData K N
  have hd : 0<P.d := by have := fsLarge_d_ge P ht;omega
  have hN : 3≤N := by omega
  have haa : lo+a<2*P.t+2 := by rcases hlo with h|h <;> omega
  have hclass := fsLarge_active_bound P haa
  have hmem : P.activeClass (lo+a)∈fsActiveClasses P lo P.t :=
    fsActiveClasses_mem.mpr ⟨lo+a,by omega,by omega,rfl⟩
  have hgroup := (fsLarge_extreme_group_idx P ht hlo hclass).mpr hmem
  have himod : i.val%P.d=P.activeClass (lo+a) := by rw [hi,Nat.mul_add_mod,Nat.mod_eq_of_lt hclass]
  have hiidx : P.activeIndex (i.val%P.d)=lo+a := by rw [himod,fsLarge_active_index]
  have hig : fsLGroup D P.d i.val=(if lo=0 then 3 else 4) := by
    change P.group (i.val%P.d)=_
    rw [himod,hgroup]
  have hphase : P.phase K N (if lo=0 then 3 else 4)=0 := by split_ifs <;> rfl
  have hrow : i.val/P.d=(if a<P.t/2 then 2*(N-K) else N-K) := by
    rw [hi,Nat.mul_add_div hd,Nat.div_eq_of_lt hclass,Nat.add_zero]
  have hlev : fsLLevel D P.d K N i.val=(if a<P.t/2 then N-3 else N-2) := by
    unfold fsLLevel
    rw [hig]
    change fsLevel K N (P.phase K N _) (_)=_
    rw [hphase,hrow]
    by_cases H : a<P.t/2
    · rw [ite_eq_left H,ite_eq_left H,fsLevel_antepenultimate hK hKN hNK hc]
    · rw [ite_eq_right H,ite_eq_right H,fsLevel_penultimate hK hKN hc]
  rcases hlo with h0|hB
  · have hg : fsLGroup D P.d i.val=3 := by rw [hig,ite_eq_left h0]
    rw [fsLarge_piece_H P ht hN hg,hlev,hiidx,h0]
    by_cases he : a<P.t/2
    · simp [he,show N-3≠N-1 by omega,show N-3≠N-2 by omega]
    · simp [he,show N-2≠N-1 by omega]
  · have hnz : lo≠0 := by omega
    have hg : fsLGroup D P.d i.val=4 := by rw [hig,ite_eq_right hnz]
    rw [fsLarge_piece_B P ht hN hg,hlev,hiidx,ite_eq_right hnz,hB]
    by_cases he : a<P.t/2
    · simp [he,show N-3≠N-1 by omega,show N-3≠N-2 by omega]
    · simp [he,show N-2≠N-1 by omega]

end LSZTightCycles.GeneralCycle
