module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargePlanRanks
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeCounts
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle Finset

theorem fsLarge_activeClass_lt_iff (P : FSLargePlan) (a c : ℕ) :
    P.activeClass a<P.activeClass c ↔ a<c := by
  unfold FSLargePlan.activeClass
  have hd := fsLarge_stride_pos P
  constructor
  · intro h
    by_contra! h'
    have H := Nat.mul_le_mul_right P.stride h'
    omega
  · intro h
    have H := Nat.mul_lt_mul_of_pos_right h hd
    omega

theorem fsLarge_activeClass_inj (P : FSLargePlan) : Function.Injective P.activeClass := by
  intro a c h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hh|hh
  · have H := (fsLarge_activeClass_lt_iff P a c).mpr hh
    omega
  · have H := (fsLarge_activeClass_lt_iff P c a).mpr hh
    omega

theorem fsLarge_group_H_idx_iff (P : FSLargePlan) {c : ℕ} (hc : c<P.d) :
    P.group c=3 ↔ ∃ a<P.t,c=P.activeClass a := by
  constructor
  · intro h
    have hgsum : P.gsum≤c := by
      by_contra! H
      unfold FSLargePlan.group at h
      split_ifs at h <;> omega
    obtain ⟨ha,hs,he⟩ := fsLarge_class_decomp P hgsum hc
    have HP : P.offset c=P.L := by
      by_contra hn
      have H := fsLarge_group_aux P (a:=P.activeIndex c) hs hn
      rw [he,h] at H
      omega
    have hactive : P.activeClass (P.activeIndex c)=c := by
      rw [HP] at he; exact he
    have H := fsLarge_group_active P (P.activeIndex c)
    rw [hactive,h] at H
    have ht : P.activeIndex c<P.t := by
      split_ifs at H <;> omega
    exact ⟨_,ht,hactive.symm⟩
  · rintro ⟨a,ha,rfl⟩
    rw [fsLarge_group_active,ite_eq_left ha]

theorem fsLarge_group_B_idx_iff (P : FSLargePlan) {c : ℕ} (hc : c<P.d) :
    P.group c=4 ↔ ∃ a, P.t≤a ∧ a<2*P.t ∧ c=P.activeClass a := by
  constructor
  · intro h
    have hgsum : P.gsum≤c := by
      by_contra! H
      unfold FSLargePlan.group at h
      split_ifs at h <;> omega
    obtain ⟨ha,hs,he⟩ := fsLarge_class_decomp P hgsum hc
    have HP : P.offset c=P.L := by
      by_contra hn
      have H := fsLarge_group_aux P (a:=P.activeIndex c) hs hn
      rw [he,h] at H
      omega
    have hactive : P.activeClass (P.activeIndex c)=c := by
      rw [HP] at he; exact he
    have H := fsLarge_group_active P (P.activeIndex c)
    rw [hactive,h] at H
    have ht : P.t≤P.activeIndex c ∧ P.activeIndex c<2*P.t := by
      split_ifs at H <;> omega
    exact ⟨_,ht.1,ht.2,hactive.symm⟩
  · rintro ⟨a,ha,ha',rfl⟩
    rw [fsLarge_group_active,ite_eq_right (not_lt_of_ge ha),ite_eq_left ha']

def fsActiveClasses (P : FSLargePlan) (lo len : ℕ) : Finset ℕ :=
  (Finset.Ico lo (lo+len)).image P.activeClass

theorem fsActiveClasses_card (P : FSLargePlan) (lo len : ℕ) :
    (fsActiveClasses P lo len).card=len := by
  unfold fsActiveClasses
  rw [card_image_of_injective _ (fsLarge_activeClass_inj P),Nat.card_Ico]
  omega

theorem fsActiveClasses_mem {P : FSLargePlan} {lo len c : ℕ} :
    c∈fsActiveClasses P lo len ↔ ∃ a,lo≤a ∧ a<lo+len ∧ P.activeClass a=c := by
  unfold fsActiveClasses
  simp only [mem_image,mem_Ico]
  constructor
  · rintro ⟨a,⟨h1,h2⟩,he⟩
    exact ⟨a,h1,h2,he⟩
  · rintro ⟨a,h1,h2,he⟩
    exact ⟨a,⟨h1,h2⟩,he⟩

theorem fsActiveClasses_bound {P : FSLargePlan} {lo len : ℕ} (h : lo+len≤2*P.t+2)
    {c : ℕ} (hc : c∈fsActiveClasses P lo len) : c<P.d := by
  obtain ⟨a,_,ha,rfl⟩ := fsActiveClasses_mem.mp hc
  exact fsLarge_active_bound P (by omega)

theorem fsActiveClasses_prefix (P : FSLargePlan) {lo len a : ℕ}
    (ha : lo≤a) (ha' : a<lo+len) :
    (fsActiveClasses P lo len).filter (fun c=>c<P.activeClass a)=fsActiveClasses P lo (a-lo) := by
  ext c
  simp only [mem_filter,fsActiveClasses_mem]
  constructor
  · rintro ⟨⟨p,hp,hp',rfl⟩,hh⟩
    exact ⟨p,hp,by have := (fsLarge_activeClass_lt_iff P p a).mp hh;omega,rfl⟩
  · rintro ⟨p,hp,hp',rfl⟩
    exact ⟨⟨p,hp,by omega,rfl⟩,(fsLarge_activeClass_lt_iff P p a).mpr (by omega)⟩

/-- At physical row q and class c, the window after a transition begins at
the next residue c+1, provided this is not a row boundary. -/
theorem fsLarge_after_val {P : FSLargePlan} {N q a : ℕ}
    (hL : 0<P.L) (ha : a<2*P.t+2) (hq : q<N)
    (i : Fin (P.d*N)) (hi : i.val=P.d*q+P.activeClass a) :
    (next i).val=P.d*q+(P.activeClass a+1) := by
  have hc : P.activeClass a+1<P.d := by
    have H := fsLarge_aux_bound P ha (show P.L+1<P.stride by unfold FSLargePlan.stride;omega)
    unfold FSLargePlan.auxClass at H
    unfold FSLargePlan.activeClass
    omega
  have H := Nat.mul_le_mul_left P.d (Nat.succ_le_of_lt hq)
  rw [Nat.mul_succ] at H
  unfold next step
  simp only [hi]
  exact Nat.mod_eq_of_lt (by omega)

theorem fsLarge_incoming_val {P : FSLargePlan} {K N q a : ℕ}
    (hN : 0<N) (ha : a<2*P.t+2)
    (i : Fin (P.d*N)) (hi : i.val=P.d*q+P.activeClass a) :
    (incoming (P.d*K) i).val=P.d*((q+K)%N)+P.activeClass a := by
  change (i.val+P.d*K)%(P.d*N)=_
  rw [hi,show P.d*q+P.activeClass a+P.d*K=P.d*(q+K)+P.activeClass a by rw [Nat.mul_add];omega]
  exact fs_mul_mod_add hN (fsLarge_active_bound P ha)

theorem fsWindow_after_R0 {d K N c0 c : ℕ} (hK : 2≤K) (hKN : K<N)
    (hNK : N<2*K) (hc0 : c0+1<d) (hc : c<d) :
    fsInWindow (d*N) (d*K) (d*(N-K)+(c0+1)) c ↔ c≤c0 := by
  have H := fs_window_row (d:=d) (N:=N) (K:=K) (b:=c0+1) (c:=c)
    (q:=N-K) (s:=0) (by omega) hc0 hc (by omega) (by omega)
  simp only [Nat.mul_zero,zero_add] at H
  rw [H]
  unfold fsStart
  by_cases h : c<c0+1
  · rw [ite_eq_left h,Nat.mod_eq_of_lt (by omega : N-(N-K+1)<N)]
    omega
  · rw [ite_eq_right h,Nat.mod_eq_of_lt (by omega : N-(N-K+0)<N)]
    omega

theorem fsWindow_after_2R0 {d K N c0 c : ℕ} (_hK : 2≤K) (hKN : K<N)
    (hNK : N<2*K) (hc0 : c0+1<d) (hc : c<d) :
    fsInWindow (d*N) (d*K) (d*(2*(N-K))+(c0+1)) c := by
  have H := fs_window_row (d:=d) (N:=N) (K:=K) (b:=c0+1) (c:=c)
    (q:=2*(N-K)) (s:=0) (by omega) hc0 hc (by omega) (by omega)
  simp only [Nat.mul_zero,zero_add] at H
  rw [H]
  unfold fsStart
  by_cases h : c<c0+1
  · rw [ite_eq_left h,Nat.mod_eq_of_lt (by omega : N-(2*(N-K)+1)<N)]
    omega
  · rw [ite_eq_right h,Nat.mod_eq_of_lt (by omega : N-(2*(N-K)+0)<N)]
    omega

theorem fsWindow_after_2RR {d K N c0 c : ℕ} (hK : 2≤K) (hKN : K<N)
    (hNK : N<2*K) (hc0 : c0+1<d) (hc : c<d) :
    fsInWindow (d*N) (d*K) (d*(2*(N-K))+(c0+1)) (d*(N-K)+c) ↔ c≤c0 := by
  rw [fs_window_row (d:=d) (N:=N) (K:=K) (b:=c0+1) (c:=c)
    (q:=2*(N-K)) (s:=N-K) (by omega) hc0 hc (by omega) (by omega)]
  unfold fsStart
  by_cases h : c<c0+1
  · rw [ite_eq_left h,Nat.mod_eq_of_lt (by omega : N-K+N-(2*(N-K)+1)<N)]
    omega
  · rw [ite_eq_right h,Nat.mod_eq_of_lt (by omega : N-K+N-(2*(N-K)+0)<N)]
    omega

/-- Row-zero window counts: row R is fully visible, row zero only the tail. -/
theorem fsWindow_row0R {d K N c0 c : ℕ} (hK : 2≤K) (hKN : K<N)
    (hNK : N<2*K) (hc0 : c0<d) (hc : c<d) :
    fsInWindow (d*N) (d*K) c0 (d*(N-K)+c) := by
  have H := fs_window_row (d:=d) (N:=N) (K:=K) (b:=c0) (c:=c)
    (q:=0) (s:=N-K) (by omega) hc0 hc (by omega) (by omega)
  simp only [Nat.mul_zero,zero_add] at H
  rw [H]
  unfold fsStart
  by_cases h : c<c0
  · rw [ite_eq_left h,show N-K+N-(0+1)=N+(N-K-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : N-K-1<N)]
    omega
  · rw [ite_eq_right h,show N-K+N-(0+0)=N+(N-K) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : N-K<N)]
    omega

theorem fsWindow_row00 {d K N c0 c : ℕ} (hK : 2≤K) (hKN : K<N)
    (hc0 : c0<d) (hc : c<d) :
    fsInWindow (d*N) (d*K) c0 c ↔ c0≤c := by
  have H := fs_window_row (d:=d) (N:=N) (K:=K) (b:=c0) (c:=c)
    (q:=0) (s:=0) (by omega) hc0 hc (by omega) (by omega)
  simp only [Nat.mul_zero,zero_add] at H
  rw [H]
  unfold fsStart
  by_cases h : c<c0
  · rw [ite_eq_left h,Nat.mod_eq_of_lt (by omega : N-(0+1)<N)]
    omega
  · rw [ite_eq_right h,show N-(0+0)=N by omega,Nat.mod_self]
    omega

end LSZTightCycles.GeneralCycle
