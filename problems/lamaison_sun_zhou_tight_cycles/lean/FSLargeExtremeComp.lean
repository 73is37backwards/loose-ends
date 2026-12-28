module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeExtremeCompCard
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeExtremeOrder
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open Finset LSZTightCycles.ShortCycle

theorem fsLarge_comp_extreme_rank (P : FSLargePlan) {K N lo a : ℕ}
    (ht : 2≤P.t) (hL : 0<P.L) (hK : 2≤K) (hKN : K<N) (hNK : N<2*K)
    (hc : Nat.Coprime K N) (hlo : lo=0 ∨ lo=P.t) (ha : a<P.t)
    (i : Fin (P.d*N))
    (hi : i.val=P.d*(if a<P.t/2 then 2*(N-K) else N-K)+P.activeClass (lo+a)) :
    let s := if a<P.t/2 then P.t+a else a
    (rankPair (P.d*K) (P.ranks K N) i).2 =
      if lo=0 then P.d*K-s else 1+s := by
  let D := P.orderData K N
  let j := incoming (P.d*K) i
  have hd6 := fsLarge_d_ge P ht
  have hd : 0<P.d := by omega
  have hk : 3≤P.d*K := by
    have := Nat.mul_le_mul_left P.d hK
    omega
  have hn : P.d*K+2≤P.d*N := by
    have H := Nat.mul_le_mul_left P.d (Nat.succ_le_of_lt hKN)
    rw [Nat.mul_succ] at H
    omega
  have hN : 0<N := by omega
  have hN3 : 3≤N := by omega
  have haa : lo+a<2*P.t+2 := by rcases hlo with h|h <;> omega
  have hclass := fsLarge_active_bound P haa
  have hmem : P.activeClass (lo+a)∈fsActiveClasses P lo P.t :=
    fsActiveClasses_mem.mpr ⟨lo+a,by omega,by omega,rfl⟩
  have hgroup := (fsLarge_extreme_group_idx P ht hlo hclass).mpr hmem
  have hjv := fsLarge_incoming_val (K:=K) (N:=N) hN haa i hi
  have hjmod : j.val%P.d=P.activeClass (lo+a) := by
    change (incoming (P.d*K) i).val%P.d=_
    rw [hjv,Nat.mul_add_mod,Nat.mod_eq_of_lt hclass]
  have hjidx : P.activeIndex (j.val%P.d)=lo+a := by rw [hjmod,fsLarge_active_index]
  have hjg : fsLGroup D P.d j.val=(if lo=0 then 3 else 4) := by
    change P.group (j.val%P.d)=_
    rw [hjmod,hgroup]
  have hp : P.phase K N (if lo=0 then 3 else 4)=0 := by split_ifs <;> rfl
  have hjphase : fsLLevel D P.d K N j.val=fsLevel K N 0 (j.val/P.d) := by
    unfold fsLLevel
    rw [hjg]
    change fsLevel K N (P.phase K N _) (_)=_
    rw [hp]
  have hjlev : fsLLevel D P.d K N j.val=
      if a<P.t/2 then N-2 else N-1 := by
    by_cases he : a<P.t/2
    · have hjrow : j.val/P.d=N-K := by
        change (incoming (P.d*K) i).val/P.d=_
        rw [hjv,ite_eq_left he,show 2*(N-K)+K=N+(N-K) by omega,Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : N-K<N),Nat.mul_add_div hd,Nat.div_eq_of_lt hclass,Nat.add_zero]
      rw [hjphase,hjrow,fsLevel_penultimate hK hKN hc,ite_eq_left he]
    · have hjrow : j.val/P.d=0 := by
        change (incoming (P.d*K) i).val/P.d=_
        rw [hjv,ite_eq_right he,show N-K+K=N by omega,Nat.mod_self,Nat.mul_add_div hd,Nat.div_eq_of_lt hclass,Nat.add_zero]
      rw [hjphase,hjrow,fsLevel_phase hN,ite_eq_right he]
  have hcount := fsLarge_comp_raw_card P ht hL hK hKN hNK hc hlo ha i hi
  dsimp only at hcount
  change rankCount (P.ranks K N) (edge (P.d*K) (next i)) j+1=_
  rcases hlo with hzero|hB
  · have hg : fsLGroup D P.d j.val=3 := by rw [hjg,ite_eq_left hzero]
    have he : fsHExtreme P K N j.val := by
      unfold fsHExtreme
      change fsLLevel D P.d K N j.val=N-1 ∨ (fsLLevel D P.d K N j.val=N-2 ∧ P.activeIndex (j.val%P.d)<P.t/2)
      rw [hjlev,hjidx,hzero]
      by_cases H : a<P.t/2 <;> simp [H]
    have H := fsLarge_rank_H_extreme P ht hN3 hc hn (next i) j (incoming_mem hk hn i) hg he
    change ((edge (P.d*K) (next i)).filter (fun x=>fsLGroup D P.d x.val=fsLGroup D P.d j.val ∧ _)).card=_ at hcount
    rw [hg] at hcount
    rw [hcount] at H
    rw [ite_eq_left hzero]
    omega
  · have hnz : lo≠0 := by omega
    have hg : fsLGroup D P.d j.val=4 := by rw [hjg,ite_eq_right hnz]
    have he : fsBExtreme P K N j.val := by
      unfold fsBExtreme
      change fsLLevel D P.d K N j.val=N-1 ∨ (fsLLevel D P.d K N j.val=N-2 ∧ P.activeIndex (j.val%P.d)-P.t<P.t/2)
      rw [hjlev,hjidx,hB]
      by_cases H : a<P.t/2 <;> simp [H]
    have H := fsLarge_rank_B_extreme P ht hN3 (edge (P.d*K) (next i)) j hg he
    change ((edge (P.d*K) (next i)).filter (fun x=>fsLGroup D P.d x.val=fsLGroup D P.d j.val ∧ _)).card=_ at hcount
    rw [hg] at hcount
    rw [hcount] at H
    rw [ite_eq_right hnz]
    omega

end LSZTightCycles.GeneralCycle
