module
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCPair
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCRotation
@[expose] public section
namespace LSZTightCycles.ShortCycle

open LSZTightCycles.GeneralCycle

theorem cc_mid_ne (k r t d : ℕ) (ht : t<ccN k r) (hd : d∈ccD k r) :
    (t+1+d)%ccN k r≠t ∧ (t+1+d)%ccN k r≠(t+1)%ccN k r := by
  obtain ⟨hd1,hd2,_,_⟩ := (ccD_mem k r d).mp hd
  have H := Nat.mod_lt (t+1+d) (by omega : 0<ccN k r)
  constructor
  · intro E
    by_cases h : t+1+d<ccN k r
    · rw [Nat.mod_eq_of_lt h] at E; omega
    · rw [Nat.mod_eq_sub_mod (by omega : ccN k r ≤ t+1+d),Nat.mod_eq_of_lt (by omega)] at E
      omega
  · intro E
    by_cases h : t+1<ccN k r
    · rw [Nat.mod_eq_of_lt h] at E
      by_cases h' : t+1+d<ccN k r
      · rw [Nat.mod_eq_of_lt h'] at E;omega
      · rw [Nat.mod_eq_sub_mod (by omega : ccN k r ≤ t+1+d),Nat.mod_eq_of_lt (by omega)] at E;omega
    · have h' : t+1=ccN k r := by omega
      rw [h',Nat.mod_self,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)] at E
      omega

theorem cc_mid_adj (k r : ℕ) (P : ℕ→ℕ)
    (hI : ∀ a b, a<ccN k r→b<ccN k r→P a=P b→a=b)
    (t : ℕ) (ht : t<ccN k r) (x : ℕ)
    (hx : x=P t ∨ x=P ((t+1)%ccN k r)) :
    ccMidCount k r P t (x+1)=ccMidCount k r P t x := by
  unfold ccMidCount
  congr 1
  ext d
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hd,hp⟩
    refine ⟨hd,?_⟩
    by_contra! h
    have H : P ((t+1+d)%ccN k r)=x := by omega
    have hn := cc_mid_ne k r t d ht hd
    have hu := Nat.mod_lt (t+1+d) (by omega : 0<ccN k r)
    rcases hx with e|e
    · exact hn.1 (hI _ _ hu ht (H.trans e))
    · exact hn.2 (hI _ _ hu (Nat.mod_lt _ (by omega)) (H.trans e))
  · rintro ⟨hd,hp⟩
    exact ⟨hd,by omega⟩

theorem cc_rankPair_adj_up (k r : ℕ) (hk : 3  ≤  k) (hr : 2  ≤  r)
    (hc : Nat.Coprime k (ccN k r)) (P : ℕ→ℕ)
    (hP : RankOrder (ccN k r) (ccPhysicalP k r P))
    (hI : ∀ a b, a<ccN k r→b<ccN k r→P a=P b→a=b)
    (t : ℕ) (ht : t<ccN k r) (h : P ((t+1)%ccN k r)=P t+1) :
    rankPair k (ccPhysicalP k r P) ⟨ccPhys k r t,cc_phys_lt k r t hr⟩ =
      (P t-ccMidCount k r P t (P t), P t-ccMidCount k r P t (P t)) := by
  rw [cc_rankPair_chain k r hk hr hc P hP t ht,h,cc_mid_adj k r P hI t ht (P t) (Or.inl rfl)]
  simp

theorem cc_rankPair_adj_down (k r : ℕ) (hk : 3  ≤  k) (hr : 2  ≤  r)
    (hc : Nat.Coprime k (ccN k r)) (P : ℕ→ℕ)
    (hP : RankOrder (ccN k r) (ccPhysicalP k r P))
    (hI : ∀ a b, a<ccN k r→b<ccN k r→P a=P b→a=b)
    (t : ℕ) (ht : t<ccN k r) (h : P t=P ((t+1)%ccN k r)+1) :
    rankPair k (ccPhysicalP k r P) ⟨ccPhys k r t,cc_phys_lt k r t hr⟩ =
      (P ((t+1)%ccN k r)-ccMidCount k r P t (P ((t+1)%ccN k r)),
       P ((t+1)%ccN k r)-ccMidCount k r P t (P ((t+1)%ccN k r))) := by
  rw [cc_rankPair_chain k r hk hr hc P hP t ht,h,cc_mid_adj k r P hI t ht _ (Or.inr rfl)]
  simp

def ccBlockChain (s t : ℕ) : ℕ := if t<s then s-t else t+1

noncomputable def ccBlockP (k r s : ℕ) : ℕ→ℕ := ccPhysicalP k r (ccBlockChain s)
noncomputable def ccDiag (k r s i : ℕ) : ℕ :=
  ccF k r (if ccUnphys k r i<s-1 then s-ccUnphys k r i-1 else ccUnphys k r i+1)
noncomputable def ccBaseDiag (k r i : ℕ) : ℕ :=
  k+1-ccF k r (ccUnphys k r i+1)

theorem ccBlockChain_inj (s a b : ℕ) (h : ccBlockChain s a=ccBlockChain s b) : a=b := by
  unfold ccBlockChain at h
  split_ifs at h <;> omega

theorem ccBlockChain_bounds (n s t : ℕ) (_hs : 1  ≤  s) (hsn : s<n) (ht : t<n) :
    1  ≤  ccBlockChain s t ∧ ccBlockChain s t ≤ n := by
  unfold ccBlockChain
  split_ifs <;> omega

theorem ccBlock_order (k r s : ℕ) (hr : 2  ≤  r) (hc : Nat.Coprime k (ccN k r))
    (hs : 1  ≤  s) (hsn : s<ccN k r) : RankOrder (ccN k r) (ccBlockP k r s) :=
  ccPhysicalP_order k r hr hc _ (fun t ht=>ccBlockChain_bounds _ _ t hs hsn ht)
    (fun a b _ _ h=>ccBlockChain_inj s a b h)

theorem ccCount_symm (k r x : ℕ) (hk : 1  ≤  k) (hr : 2  ≤  r) (hx : x ≤ ccN k r) :
    ((ccD k r).filter (fun d=>ccN k r-x ≤ d)).card=ccCount k r x := by
  unfold ccCount
  apply Finset.card_bij' (fun d _=>ccN k r-1-d) (fun d _=>ccN k r-1-d)
  · intro d hd
    obtain ⟨hD,hl⟩ := Finset.mem_filter.mp hd
    have H := (ccD_mem k r d).mp hD
    exact Finset.mem_filter.mpr ⟨ccD_symm k r d hk hr hD,by omega⟩
  · intro d hd
    obtain ⟨hD,hl⟩ := Finset.mem_filter.mp hd
    have H := (ccD_mem k r d).mp hD
    exact Finset.mem_filter.mpr ⟨ccD_symm k r d hk hr hD,by omega⟩
  · intro d hd
    have H := (ccD_mem k r d).mp (Finset.mem_filter.mp hd).1
    omega
  · intro d hd
    have H := (ccD_mem k r d).mp (Finset.mem_filter.mp hd).1
    omega

theorem ccBlock_mid_desc (k r s t : ℕ) (hsn : s<ccN k r) (ht : t<s-1) :
    ccMidCount k r (ccBlockChain s) t (s-t-1)=ccCount k r (s-t-1) := by
  unfold ccMidCount ccCount
  congr 1
  ext d
  simp only [Finset.mem_filter,and_congr_right_iff]
  intro hd
  obtain ⟨hd1,hd2,_,_⟩ := (ccD_mem k r d).mp hd
  by_cases h : t+1+d<ccN k r
  · rw [Nat.mod_eq_of_lt h]
    unfold ccBlockChain
    split_ifs <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega : ccN k r ≤ t+1+d),Nat.mod_eq_of_lt (by omega)]
    unfold ccBlockChain
    split_ifs <;> omega

theorem ccBlock_mid_inc (k r s t : ℕ) (hk : 1  ≤  k) (hr : 2  ≤  r)
    (hst : s ≤ t) (ht : t<ccN k r-1) :
    ccMidCount k r (ccBlockChain s) t (t+1)=ccCount k r (t+1) := by
  rw [←ccCount_symm k r (t+1) hk hr (by omega)]
  unfold ccMidCount
  congr 1
  ext d
  simp only [Finset.mem_filter,and_congr_right_iff]
  intro hd
  obtain ⟨hd1,hd2,_,_⟩ := (ccD_mem k r d).mp hd
  by_cases h : t+1+d<ccN k r
  · rw [Nat.mod_eq_of_lt h]
    unfold ccBlockChain
    split_ifs <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega : ccN k r ≤ t+1+d),Nat.mod_eq_of_lt (by omega)]
    unfold ccBlockChain
    split_ifs <;> omega

theorem ccBlock_first_mid (k r s : ℕ) (hk : 1  ≤  k) (hr : 2  ≤  r)
    (hs : 1  ≤  s) (hsn : s<ccN k r) :
    ccMidCount k r (ccBlockChain s) (s-1) (s+1)=ccCount k r s := by
  rw [←ccCount_symm k r s hk hr hsn.le]
  unfold ccMidCount
  congr 1
  ext d
  simp only [Finset.mem_filter,and_congr_right_iff]
  intro hd
  obtain ⟨hd1,hd2,_,_⟩ := (ccD_mem k r d).mp hd
  rw [Nat.sub_add_cancel hs]
  by_cases h : s+d<ccN k r
  · rw [Nat.mod_eq_of_lt h]
    unfold ccBlockChain
    split_ifs <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega : ccN k r ≤ s+d),Nat.mod_eq_of_lt (by omega)]
    unfold ccBlockChain
    split_ifs <;> omega

theorem ccBlock_mid_one (k r s t : ℕ) (hs : 1  ≤  s) (hsn : s<ccN k r) :
    ccMidCount k r (ccBlockChain s) t 1=0 := by
  unfold ccMidCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  have H := ccBlockChain_bounds (ccN k r) s ((t+1+d)%ccN k r) hs hsn (Nat.mod_lt _ (by omega))
  have hp := (Finset.mem_filter.mp hd).2
  omega

theorem ccBlock_last_mid (k r s : ℕ) (hs : 1  ≤  s) (hsn : s<ccN k r) :
    ccMidCount k r (ccBlockChain s) (ccN k r-1) s=ccCount k r s := by
  unfold ccMidCount ccCount
  congr 1
  ext d
  simp only [Finset.mem_filter,and_congr_right_iff]
  intro hd
  obtain ⟨hd1,hd2,_,_⟩ := (ccD_mem k r d).mp hd
  rw [Nat.sub_add_cancel (by omega : 1  ≤  ccN k r),Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  unfold ccBlockChain
  split_ifs <;> omega

theorem ccBlock_last_max (k r s : ℕ) (hk : 1  ≤  k) (hr : 2  ≤  r)
    (hc : Nat.Coprime k (ccN k r)) (hs : 1  ≤  s) (hsn : s<ccN k r) :
    ccMidCount k r (ccBlockChain s) (ccN k r-1) (ccN k r)=r-1 := by
  unfold ccMidCount
  rw [←ccD_card k r hk hr hc]
  congr 1
  ext d
  simp only [Finset.mem_filter,and_iff_left_iff_imp]
  intro hd
  obtain ⟨hd1,hd2,_,_⟩ := (ccD_mem k r d).mp hd
  rw [Nat.sub_add_cancel (by omega : 1  ≤  ccN k r),Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  unfold ccBlockChain
  split_ifs <;> omega

theorem ccBlock_pair (k r s t : ℕ) (hk : 3  ≤  k) (hr : 2  ≤  r)
    (hc : Nat.Coprime k (ccN k r)) (hs : 1  ≤  s) (hsn : s<ccN k r) (ht : t<ccN k r) :
    rankPair k (ccBlockP k r s) ⟨ccPhys k r t,cc_phys_lt k r t hr⟩ =
      if t=s-1 then (1,ccF k r s) else if t=ccN k r-1 then (k,ccF k r s)
      else if t<s-1 then (ccF k r (s-t-1),ccF k r (s-t-1))
      else (ccF k r (t+1),ccF k r (t+1)) := by
  have hP := ccBlock_order k r s hr hc hs hsn
  have hI : ∀ a b, a<ccN k r→b<ccN k r→ccBlockChain s a=ccBlockChain s b→a=b :=
    fun a b _ _ h=>ccBlockChain_inj s a b h
  by_cases hfirst : t=s-1
  · subst t
    rw [ite_eq_left rfl]
    unfold ccBlockP
    rw [cc_rankPair_chain k r hk hr hc _ hP _ (by omega)]
    have H1 : ccBlockChain s (s-1)=1 := by unfold ccBlockChain;rw [ite_eq_left (by omega)];omega
    have H2 : ccBlockChain s ((s-1+1)%ccN k r)=s+1 := by
      rw [Nat.sub_add_cancel hs,Nat.mod_eq_of_lt hsn]
      simp [ccBlockChain]
    rw [H1,H2,ccBlock_mid_one k r s _ hs hsn,ccBlock_first_mid k r s (by omega) hr hs hsn]
    simp [ccF,show 0<s by omega]
  rw [ite_eq_right hfirst]
  by_cases hlast : t=ccN k r-1
  · subst t
    rw [ite_eq_left rfl]
    unfold ccBlockP
    rw [cc_rankPair_chain k r hk hr hc _ hP _ (by omega)]
    have H1 : ccBlockChain s (ccN k r-1)=ccN k r := by
      unfold ccBlockChain;rw [ite_eq_right (by omega)];omega
    have H2 : ccBlockChain s ((ccN k r-1+1)%ccN k r)=s := by
      rw [Nat.sub_add_cancel (by omega : 1  ≤  ccN k r),Nat.mod_self]
      simp [ccBlockChain,show 0<s by omega]
    rw [H1,H2,ccBlock_last_mid k r s hs hsn,ccBlock_last_max k r s (by omega) hr hc hs hsn]
    simp [ccF,show s<ccN k r from hsn,show ¬ ccN k r<s by omega]
    unfold ccN
    omega
  rw [ite_eq_right hlast]
  have hnext : t+1<ccN k r := by omega
  by_cases hdesc : t<s-1
  · rw [ite_eq_left hdesc]
    unfold ccBlockP
    have H1 : ccBlockChain s t=s-t := by unfold ccBlockChain; rw [ite_eq_left (by omega)]
    have H2 : ccBlockChain s ((t+1)%ccN k r)=s-t-1 := by
      rw [Nat.mod_eq_of_lt hnext]
      unfold ccBlockChain;rw [ite_eq_left (by omega)];omega
    have hadj : ccBlockChain s t=ccBlockChain s ((t+1)%ccN k r)+1 := by rw [H1,H2];omega
    rw [cc_rankPair_adj_down k r hk hr hc _ hP hI t ht hadj,H2,ccBlock_mid_desc k r s t hsn hdesc]
    rfl
  · rw [ite_eq_right hdesc]
    have hst : s ≤ t := by omega
    unfold ccBlockP
    have H1 : ccBlockChain s t=t+1 := by unfold ccBlockChain;rw [ite_eq_right (by omega)]
    have H2 : ccBlockChain s ((t+1)%ccN k r)=t+2 := by
      rw [Nat.mod_eq_of_lt hnext]
      unfold ccBlockChain;rw [ite_eq_right (by omega)]
    have hadj : ccBlockChain s ((t+1)%ccN k r)=ccBlockChain s t+1 := by rw [H1,H2]
    rw [cc_rankPair_adj_up k r hk hr hc _ hP hI t ht hadj,H1,ccBlock_mid_inc k r s t (by omega) hr hst (by omega)]
    rfl

end LSZTightCycles.ShortCycle
