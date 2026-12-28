module
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCWords
@[expose] public section
namespace LSZTightCycles.ShortCycle

open LSZTightCycles.GeneralCycle

def ccSpecialChain (n t : ℕ) : ℕ := if t=0 then n else if t=n-1 then 1 else t+1
noncomputable def ccSpecialP (k r : ℕ) : ℕ→ℕ := ccPhysicalP k r (ccSpecialChain (ccN k r))

theorem ccSpecialChain_inj (n a b : ℕ) (ha : a<n) (hb : b<n)
    (h : ccSpecialChain n a=ccSpecialChain n b) : a=b := by
  unfold ccSpecialChain at h
  split_ifs at h <;> omega

theorem ccSpecialChain_bounds (n t : ℕ) (ht : t<n) :
    1 ≤ ccSpecialChain n t ∧ ccSpecialChain n t≤n := by
  unfold ccSpecialChain
  split_ifs <;> omega

theorem ccSpecial_order (k r : ℕ) (hr : 2 ≤ r) (hc : Nat.Coprime k (ccN k r)) :
    RankOrder (ccN k r) (ccSpecialP k r) :=
  ccPhysicalP_order k r hr hc _ (fun t ht=>ccSpecialChain_bounds _ t ht)
    (fun a b ha hb h=>ccSpecialChain_inj _ a b ha hb h)

theorem cc_phys_penult_small (k r : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r) (hrk : r<k) :
    ccPhys k r (ccN k r-2)=2*r := by
  have E := cc_phys_succ k r (ccN k r-2) hr
  rw [show ccN k r-2+1=ccN k r-1 by unfold ccN;omega,cc_phys_last k r (by omega) hr] at E
  have H := cc_phys_lt k r (ccN k r-2) hr
  have hwrap : ccN k r ≤ ccPhys k r (ccN k r-2)+k := by
    by_contra! h
    rw [Nat.mod_eq_of_lt h] at E
    omega
  have hrem : ccPhys k r (ccN k r-2)+k-ccN k r<ccN k r := by unfold ccN at *;omega
  rw [Nat.mod_eq_sub_mod hwrap,Nat.mod_eq_of_lt hrem] at E
  unfold ccN at *
  omega

theorem ccD_not_one_small (k r : ℕ) (hr : 2 ≤ r) (hrk : r<k) :
    1∉ccD k r := by
  intro h
  have H := ((ccD_mem k r 1).mp h).2.2.2
  rw [cc_phys_one k r hr] at H
  omega

theorem ccD_not_penult_small (k r : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r) (hrk : r<k) :
    ccN k r-2∉ccD k r := by
  intro h
  have H := ((ccD_mem k r _).mp h).2.2.2
  rw [cc_phys_penult_small k r hk hr hrk] at H
  omega

theorem ccSpecial_mid_zero_range (k r d : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r) (hrk : r<k)
    (hd : d∈ccD k r) :
    2<ccSpecialChain (ccN k r) ((0+1+d)%ccN k r) ∧
      ccSpecialChain (ccN k r) ((0+1+d)%ccN k r)<ccN k r := by
  obtain ⟨hd1,hd2,_,_⟩ := (ccD_mem k r d).mp hd
  have H : d≠ccN k r-2 := by rintro rfl;exact ccD_not_penult_small k r hk hr hrk hd
  rw [Nat.mod_eq_of_lt (by omega)]
  unfold ccSpecialChain
  split_ifs <;> omega

theorem ccSpecial_mid_last_range (k r d : ℕ) (hd : d∈ccD k r) :
    1<ccSpecialChain (ccN k r) ((ccN k r-1+1+d)%ccN k r) ∧
      ccSpecialChain (ccN k r) ((ccN k r-1+1+d)%ccN k r)<ccN k r := by
  obtain ⟨hd1,hd2,_,_⟩ := (ccD_mem k r d).mp hd
  rw [Nat.sub_add_cancel (by omega : 1 ≤ ccN k r),Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  unfold ccSpecialChain
  split_ifs <;> omega

theorem ccSpecial_mid_penult_range (k r d : ℕ) (hr : 2 ≤ r) (hrk : r<k)
    (hd : d∈ccD k r) :
    1<ccSpecialChain (ccN k r) ((ccN k r-2+1+d)%ccN k r) ∧
      ccSpecialChain (ccN k r) ((ccN k r-2+1+d)%ccN k r)<ccN k r-1 := by
  obtain ⟨hd1,hd2,_,_⟩ := (ccD_mem k r d).mp hd
  have H : d≠1 := by rintro rfl;exact ccD_not_one_small k r hr hrk hd
  rw [Nat.mod_eq_sub_mod (by omega : ccN k r≤ccN k r-2+1+d),Nat.mod_eq_of_lt (by omega)]
  unfold ccSpecialChain
  split_ifs <;> omega

theorem ccMidCount_eq_zero (k r : ℕ) (P : ℕ→ℕ) (t c : ℕ)
    (H : ∀ d∈ccD k r,c≤P ((t+1+d)%ccN k r)) :
    ccMidCount k r P t c=0 := by
  unfold ccMidCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hd
  exact (not_lt_of_ge (H d h1)) h2

theorem ccMidCount_eq_full (k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r)
    (hc : Nat.Coprime k (ccN k r)) (P : ℕ→ℕ) (t c : ℕ)
    (H : ∀ d∈ccD k r,P ((t+1+d)%ccN k r)<c) :
    ccMidCount k r P t c=r-1 := by
  unfold ccMidCount
  rw [←ccD_card k r hk hr hc]
  congr 1
  ext d
  simp only [Finset.mem_filter,and_iff_left_iff_imp]
  exact H d

theorem ccSpecial_pair_zero (k r : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r) (hrk : r<k)
    (hc : Nat.Coprime k (ccN k r)) :
    rankPair k (ccSpecialP k r) (⟨0,by unfold ccN;omega⟩ : Fin (ccN k r))=(k,2) := by
  have hP := ccSpecial_order k r hr hc
  have Hphys : (⟨0,by unfold ccN;omega⟩ : Fin (ccN k r)) =
      ⟨ccPhys k r 0,cc_phys_lt k r 0 hr⟩ := Fin.ext (cc_phys_zero k r).symm
  rw [Hphys]
  unfold ccSpecialP
  rw [cc_rankPair_chain k r hk hr hc _ hP 0 (by unfold ccN;omega)]
  have H1 : ccSpecialChain (ccN k r) 0=ccN k r := by simp [ccSpecialChain]
  have H2 : ccSpecialChain (ccN k r) ((0+1)%ccN k r)=2 := by
    rw [Nat.zero_add,Nat.mod_eq_of_lt (by unfold ccN;omega)]
    simp [ccSpecialChain,show 1≠ccN k r-1 by unfold ccN;omega]
  rw [H1,H2,ccMidCount_eq_full k r (by omega) hr hc _ 0 _ (fun d hd=>(ccSpecial_mid_zero_range k r d hk hr hrk hd).2),
    ccMidCount_eq_zero k r _ 0 2 (fun d hd=>(ccSpecial_mid_zero_range k r d hk hr hrk hd).1.le)]
  simp [show 2<ccN k r by unfold ccN;omega,show ¬ ccN k r<2 by unfold ccN;omega]
  unfold ccN
  omega

theorem ccSpecial_pair_last (k r : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r)
    (hc : Nat.Coprime k (ccN k r)) :
    rankPair k (ccSpecialP k r) (⟨r,by unfold ccN;omega⟩ : Fin (ccN k r))=(1,k) := by
  have hP := ccSpecial_order k r hr hc
  have Hphys : (⟨r,by unfold ccN;omega⟩ : Fin (ccN k r)) =
      ⟨ccPhys k r (ccN k r-1),cc_phys_lt k r _ hr⟩ := Fin.ext (cc_phys_last k r (by omega) hr).symm
  rw [Hphys]
  unfold ccSpecialP
  rw [cc_rankPair_chain k r hk hr hc _ hP _ (by unfold ccN;omega)]
  have H1 : ccSpecialChain (ccN k r) (ccN k r-1)=1 := by
    simp [ccSpecialChain,show ccN k r-1≠0 by unfold ccN;omega]
  have H2 : ccSpecialChain (ccN k r) ((ccN k r-1+1)%ccN k r)=ccN k r := by
    rw [Nat.sub_add_cancel (by unfold ccN;omega : 1 ≤ ccN k r),Nat.mod_self]
    simp [ccSpecialChain]
  rw [H1,H2,
    ccMidCount_eq_zero k r _ _ 1 (fun d hd=>(ccSpecial_mid_last_range k r d hd).1.le),
    ccMidCount_eq_full k r (by omega) hr hc _ _ _ (fun d hd=>(ccSpecial_mid_last_range k r d hd).2)]
  simp [show 1<ccN k r by unfold ccN;omega,show ¬ ccN k r<1 by unfold ccN;omega]
  unfold ccN
  omega

theorem ccSpecial_pair_penult (k r : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r) (hrk : r<k)
    (hc : Nat.Coprime k (ccN k r)) :
    rankPair k (ccSpecialP k r) (⟨2*r,by unfold ccN;omega⟩ : Fin (ccN k r))=(k-1,1) := by
  have hP := ccSpecial_order k r hr hc
  have Hphys : (⟨2*r,by unfold ccN;omega⟩ : Fin (ccN k r)) =
      ⟨ccPhys k r (ccN k r-2),cc_phys_lt k r _ hr⟩ := Fin.ext (cc_phys_penult_small k r hk hr hrk).symm
  rw [Hphys]
  unfold ccSpecialP
  rw [cc_rankPair_chain k r hk hr hc _ hP _ (by unfold ccN;omega)]
  have H1 : ccSpecialChain (ccN k r) (ccN k r-2)=ccN k r-1 := by
    unfold ccSpecialChain
    split_ifs <;> unfold ccN at * <;> omega
  have H2 : ccSpecialChain (ccN k r) ((ccN k r-2+1)%ccN k r)=1 := by
    rw [show ccN k r-2+1=ccN k r-1 by unfold ccN;omega,Nat.mod_eq_of_lt (by unfold ccN;omega)]
    simp [ccSpecialChain,show ccN k r-1≠0 by unfold ccN;omega]
  rw [H1,H2,ccMidCount_eq_full k r (by omega) hr hc _ _ _ (fun d hd=>(ccSpecial_mid_penult_range k r d hr hrk hd).2),
    ccMidCount_eq_zero k r _ _ 1 (fun d hd=>(ccSpecial_mid_penult_range k r d hr hrk hd).1.le)]
  simp [show 1<ccN k r-1 by unfold ccN;omega,show ¬ ccN k r-1<1 by unfold ccN;omega]
  unfold ccN
  omega

theorem ccSpecial_pair_other (k r : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r) (hrk : r<k)
    (hc : Nat.Coprime k (ccN k r)) (i : Fin (ccN k r))
    (h0 : i.val≠0) (h1 : i.val≠r) (h2 : i.val≠2*r) :
    (rankPair k (ccSpecialP k r) i).1=(rankPair k (ccSpecialP k r) i).2 := by
  let t:=ccUnphys k r i.val
  have ht := cc_unphys_lt k r i.val hr
  have hi : (⟨ccPhys k r t,cc_phys_lt k r t hr⟩ : Fin (ccN k r))=i :=
    Fin.ext (cc_phys_unphys k r i.val hr hc i.isLt)
  have ht0 : t≠0 := by
    intro H;have E:=congrArg Fin.val hi
    change ccPhys k r t=i.val at E
    rw [H,cc_phys_zero] at E
    exact h0 E.symm
  have ht1 : t≠ccN k r-1 := by
    intro H;have E:=congrArg Fin.val hi
    change ccPhys k r t=i.val at E
    rw [H,cc_phys_last k r (by omega) hr] at E
    exact h1 E.symm
  have ht2 : t≠ccN k r-2 := by
    intro H;have E:=congrArg Fin.val hi
    change ccPhys k r t=i.val at E
    rw [H,cc_phys_penult_small k r hk hr hrk] at E
    exact h2 E.symm
  change t<ccN k r at ht
  have hadj : ccSpecialChain (ccN k r) ((t+1)%ccN k r)=ccSpecialChain (ccN k r) t+1 := by
    rw [Nat.mod_eq_of_lt (by omega)]
    unfold ccSpecialChain
    rw [ite_eq_right (by omega : t+1≠0),ite_eq_right (by omega : t+1≠ccN k r-1),
      ite_eq_right ht0,ite_eq_right ht1]
  have hP := ccSpecial_order k r hr hc
  have H := cc_rankPair_adj_up k r hk hr hc _ hP
    (fun a b ha hb he=>ccSpecialChain_inj _ a b ha hb he) t ht hadj
  change rankPair k (ccSpecialP k r) ⟨ccPhys k r t,cc_phys_lt k r t hr⟩=_ at H
  rw [hi] at H
  rw [H]
end LSZTightCycles.ShortCycle
