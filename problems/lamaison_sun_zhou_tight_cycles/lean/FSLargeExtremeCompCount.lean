module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeExtremeBase
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open Finset LSZTightCycles.ShortCycle

theorem fsLarge_extreme_group_idx (P : FSLargePlan) {lo : ℕ} (ht : 2≤P.t)
    (hlo : lo=0 ∨ lo=P.t) {c : ℕ} (hc : c<P.d) :
    P.group c=(if lo=0 then 3 else 4) ↔ c∈fsActiveClasses P lo P.t := by
  rcases hlo with rfl|rfl
  · rw [ite_eq_left rfl,fsLarge_group_H_idx_iff P hc,fsActiveClasses_mem]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a,Nat.zero_le _,by omega,rfl⟩
    · rintro ⟨a,ha,hb,rfl⟩
      exact ⟨a,by omega,rfl⟩
  · rw [ite_eq_right (by omega : P.t≠0),fsLarge_group_B_idx_iff P hc,fsActiveClasses_mem]
    constructor
    · rintro ⟨a,ha,hb,rfl⟩
      exact ⟨a,ha,by omega,rfl⟩
    · rintro ⟨a,ha,hb,rfl⟩
      exact ⟨a,ha,by omega,rfl⟩

theorem fsLarge_comp_raw_filter (P : FSLargePlan) {K N lo a : ℕ}
    (ht : 2≤P.t) (_hL : 0<P.L) (hK : 2≤K) (hKN : K<N) (hNK : N<2*K)
    (hc : Nat.Coprime K N) (hlo : lo=0 ∨ lo=P.t) (ha : a<P.t)
    (i : Fin (P.d*N))
    (hi : i.val=P.d*(if a<P.t/2 then 2*(N-K) else N-K)+P.activeClass (lo+a)) :
    let D := P.orderData K N
    let j := incoming (P.d*K) i
    (edge (P.d*K) (next i)).filter
       (fun x => fsLGroup D P.d x.val=fsLGroup D P.d j.val ∧
         fsLRaw D P.d K N j.val<fsLRaw D P.d K N x.val) =
      if a<P.t/2 then
        fsRowSet P.d K N (next i) 0 (fsActiveClasses P lo P.t) ∪
        fsRowSet P.d K N (next i) (N-K) (fsActiveClasses P lo a)
      else fsRowSet P.d K N (next i) 0 (fsActiveClasses P lo a) := by
  let D := P.orderData K N
  let j := incoming (P.d*K) i
  have hd : 0<P.d := by have := fsLarge_d_ge P ht;omega
  have hN : 0<N := by omega
  have hN3 : 3≤N := by omega
  have haa : lo+a<2*P.t+2 := by rcases hlo with h|h <;> omega
  have hclass := fsLarge_active_bound P haa
  have hmem : P.activeClass (lo+a)∈fsActiveClasses P lo P.t :=
    fsActiveClasses_mem.mpr ⟨lo+a,by omega,by omega,rfl⟩
  have hgroup := (fsLarge_extreme_group_idx P ht hlo hclass).mpr hmem
  have hphase : P.phase K N (if lo=0 then 3 else 4)=0 := by split_ifs <;> rfl
  have hjv := fsLarge_incoming_val (K:=K) (N:=N) hN haa i hi
  have hjmod : j.val%P.d=P.activeClass (lo+a) := by
    change (incoming (P.d*K) i).val%P.d=_
    rw [hjv,Nat.mul_add_mod,Nat.mod_eq_of_lt hclass]
  have hjg : fsLGroup D P.d j.val=(if lo=0 then 3 else 4) := by
    change P.group (j.val%P.d)=_
    rw [hjmod,hgroup]
  have hlevel (x : Fin (P.d*N)) (hx : fsLGroup D P.d x.val=fsLGroup D P.d j.val) :
      fsLLevel D P.d K N x.val=fsLevel K N 0 (x.val/P.d) := by
    unfold fsLLevel
    rw [hx,hjg]
    change fsLevel K N (P.phase K N _) (_)=_
    rw [hphase]
  have hq (x : Fin (P.d*N)) : x.val/P.d<N :=
    (Nat.div_lt_iff_lt_mul hd).mpr (by simpa only [mul_comm] using x.isLt)
  have h0 := fsLevel_phase (K:=K) (N:=N) (phase:=0) hN
  have hR := fsLevel_penultimate hK hKN hc
  have hc0 (x : Fin (P.d*N)) :
      P.activeClass (lo+a)>x.val%P.d ∧ x.val%P.d∈fsActiveClasses P lo P.t ↔
      x.val%P.d∈fsActiveClasses P lo a := by
    have hp := fsActiveClasses_prefix P (lo:=lo) (len:=P.t) (a:=lo+a) (by omega) (by omega)
    rw [show lo+a-lo=a by omega] at hp
    rw [←hp,mem_filter,and_comm]
  have hg (x : Fin (P.d*N)) :
      fsLGroup D P.d x.val=fsLGroup D P.d j.val ↔ x.val%P.d∈fsActiveClasses P lo P.t := by
    rw [hjg]
    exact fsLarge_extreme_group_idx P ht hlo (Nat.mod_lt _ hd)
  dsimp only
  by_cases he : a<P.t/2
  · rw [ite_eq_left he]
    have hjrow : j.val/P.d=N-K := by
      change (incoming (P.d*K) i).val/P.d=_
      rw [hjv,ite_eq_left he,show 2*(N-K)+K=N+(N-K) by omega,Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : N-K<N),Nat.mul_add_div hd,Nat.div_eq_of_lt hclass,Nat.add_zero]
    have hjlev : fsLLevel D P.d K N j.val=N-2 := by
      rw [hlevel j rfl,hjrow,hR]
    ext x
    simp only [mem_filter,mem_union,fsRowSet]
    constructor
    · rintro ⟨hx,hxg,hxraw⟩
      rw [fsLRaw_lt_iff hd,hjlev,hjmod] at hxraw
      rw [hlevel x hxg] at hxraw
      have hl := fsLevel_bound (K:=K) (N:=N) (phase:=0) (q:=x.val/P.d) hN
      rcases hxraw with hlt|⟨heq,hlt⟩
      · have E : fsLevel K N 0 (x.val/P.d)=N-1 := by omega
        have hrow := fsLevel_inj hN hc (hq x) (by omega : 0<N) (E.trans h0.symm)
        exact Or.inl ⟨hx,hrow,(hg x).mp hxg⟩
      · have E : fsLevel K N 0 (x.val/P.d)=N-2 := by omega
        have hrow := fsLevel_inj hN hc (hq x) (by omega : N-K<N) (E.trans hR.symm)
        exact Or.inr ⟨hx,hrow,(hc0 x).mp ⟨hlt,(hg x).mp hxg⟩⟩
    · rintro (⟨hx,hrow,hmem⟩|⟨hx,hrow,hmem⟩)
      · have hxg := (hg x).mpr hmem
        refine ⟨hx,hxg,?_⟩
        rw [fsLRaw_lt_iff hd,hjlev,hlevel x hxg,hrow,h0]
        exact Or.inl (by omega)
      · obtain ⟨hlt,hm⟩ := (hc0 x).mpr hmem
        have hxg := (hg x).mpr hm
        refine ⟨hx,hxg,?_⟩
        rw [fsLRaw_lt_iff hd,hjlev,hlevel x hxg,hrow,hR,hjmod]
        exact Or.inr ⟨rfl,hlt⟩
  · rw [ite_eq_right he]
    have hjrow : j.val/P.d=0 := by
      change (incoming (P.d*K) i).val/P.d=_
      rw [hjv,ite_eq_right he,show N-K+K=N by omega,Nat.mod_self,Nat.mul_add_div hd,Nat.div_eq_of_lt hclass,Nat.add_zero]
    have hjlev : fsLLevel D P.d K N j.val=N-1 := by
      rw [hlevel j rfl,hjrow,h0]
    ext x
    simp only [mem_filter,fsRowSet]
    constructor
    · rintro ⟨hx,hxg,hxraw⟩
      rw [fsLRaw_lt_iff hd,hjlev,hjmod] at hxraw
      rw [hlevel x hxg] at hxraw
      have hl := fsLevel_bound (K:=K) (N:=N) (phase:=0) (q:=x.val/P.d) hN
      have heq : fsLevel K N 0 (x.val/P.d)=N-1 := by omega
      have hlt : x.val%P.d<P.activeClass (lo+a) := by omega
      have hrow := fsLevel_inj hN hc (hq x) (by omega : 0<N) (heq.trans h0.symm)
      exact ⟨hx,hrow,(hc0 x).mp ⟨hlt,(hg x).mp hxg⟩⟩
    · rintro ⟨hx,hrow,hmem⟩
      obtain ⟨hlt,hm⟩ := (hc0 x).mpr hmem
      have hxg := (hg x).mpr hm
      refine ⟨hx,hxg,?_⟩
      rw [fsLRaw_lt_iff hd,hjlev,hlevel x hxg,hrow,h0,hjmod]
      exact Or.inr ⟨rfl,hlt⟩

end LSZTightCycles.GeneralCycle
