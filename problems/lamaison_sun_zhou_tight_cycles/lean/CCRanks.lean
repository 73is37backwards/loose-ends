module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic
@[expose] public section
namespace LSZTightCycles.ShortCycle

def ccN (k r : ℕ) : ℕ := k+r
def ccPhys (k r t : ℕ) : ℕ := (t*k)%ccN k r
noncomputable def ccInv (k r : ℕ) : ℕ := ((k : ZMod (ccN k r))⁻¹).val
noncomputable def ccUnphys (k r i : ℕ) : ℕ := (i*ccInv k r)%ccN k r

theorem cc_inv_mul (k r : ℕ) (hr : 2 ≤ r) (hc : Nat.Coprime k (ccN k r)) :
    (k*ccInv k r)%ccN k r=1 := by
  have H := congrArg ZMod.val (ZMod.mul_val_inv hc)
  rw [← Nat.cast_mul, ZMod.val_natCast, ZMod.val_one''] at H
  · exact H
  · unfold ccN; omega

theorem cc_phys_lt (k r t : ℕ) (hr : 2 ≤ r) : ccPhys k r t<ccN k r :=
  Nat.mod_lt _ (by unfold ccN; omega)

theorem cc_unphys_lt (k r i : ℕ) (hr : 2 ≤ r) :
    ccUnphys k r i<ccN k r :=
  Nat.mod_lt _ (by unfold ccN; omega)

theorem cc_phys_unphys (k r i : ℕ) (hr : 2 ≤ r) (hc : Nat.Coprime k (ccN k r))
    (hi : i<ccN k r) : ccPhys k r (ccUnphys k r i)=i := by
  unfold ccPhys ccUnphys
  rw [Nat.mod_mul_mod, mul_assoc, mul_comm (ccInv k r) k, ← Nat.mul_mod_mod, cc_inv_mul k r hr hc]
  simp [Nat.mod_eq_of_lt hi]

theorem cc_unphys_phys (k r t : ℕ) (hr : 2 ≤ r) (hc : Nat.Coprime k (ccN k r))
    (ht : t<ccN k r) : ccUnphys k r (ccPhys k r t)=t := by
  unfold ccPhys ccUnphys
  rw [Nat.mod_mul_mod, mul_assoc, ← Nat.mul_mod_mod, cc_inv_mul k r hr hc]
  simp [Nat.mod_eq_of_lt ht]

theorem cc_phys_inj (k r a b : ℕ) (hr : 2 ≤ r) (hc : Nat.Coprime k (ccN k r))
    (ha : a<ccN k r) (hb : b<ccN k r) (h : ccPhys k r a=ccPhys k r b) : a=b := by
  have H := congrArg (ccUnphys k r) h
  rwa [cc_unphys_phys k r a hr hc ha,cc_unphys_phys k r b hr hc hb] at H

theorem cc_phys_add (k r a b : ℕ) :
    ccPhys k r (a+b)=(ccPhys k r a+ccPhys k r b)%ccN k r := by
  unfold ccPhys
  rw [add_mul,Nat.add_mod]

theorem cc_phys_last (k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ccPhys k r (ccN k r-1)=r := by
  have H : (ccN k r-1)*k=(k-1)*ccN k r+r := by
    rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul,mul_comm (ccN k r) k]
    have hb : ccN k r≤k*ccN k r := by
      simpa using Nat.mul_le_mul_right (ccN k r) hk
    unfold ccN at *
    omega
  unfold ccPhys
  rw [H,Nat.mul_add_mod', Nat.mod_eq_of_lt (by unfold ccN; omega)]

theorem cc_unphys_add (k r a b : ℕ) :
    ccUnphys k r (a+b)=(ccUnphys k r a+ccUnphys k r b)%ccN k r := by
  unfold ccUnphys
  rw [add_mul,Nat.add_mod]

def ccD (k r : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (ccN k r-1)).filter (fun d=>1 ≤ ccPhys k r d ∧ ccPhys k r d<r)

theorem ccD_mem (k r d : ℕ) :
    d∈ccD k r ↔ 1 ≤ d ∧ d<ccN k r-1 ∧ 1 ≤ ccPhys k r d ∧ ccPhys k r d<r := by
  simp [ccD,and_assoc]

theorem ccD_mem_iff (k r d : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    d∈ccD k r ↔ d<ccN k r ∧ 1 ≤ ccPhys k r d ∧ ccPhys k r d<r := by
  rw [ccD_mem]
  constructor
  · intro H; exact ⟨by omega,H.2.2⟩
  · rintro ⟨hd,h1,h2⟩
    refine ⟨?_,?_,h1,h2⟩
    · by_contra! H
      have hh : d=0 := by omega
      subst d
      simp [ccPhys] at h1
    · by_contra! H
      have hh : d=ccN k r-1 := by omega
      rw [hh,cc_phys_last k r hk hr] at h2
      omega

theorem ccD_image (k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r)
    (hc : Nat.Coprime k (ccN k r)) :
    ccD k r=(Finset.Ico 1 r).image (ccUnphys k r) := by
  ext d
  rw [ccD_mem_iff k r d hk hr,Finset.mem_image]
  constructor
  · rintro ⟨hd,h1,h2⟩
    exact ⟨ccPhys k r d,Finset.mem_Ico.mpr ⟨h1,h2⟩,cc_unphys_phys k r d hr hc hd⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp ha
    refine ⟨cc_unphys_lt k r a hr,?_⟩
    rw [cc_phys_unphys k r a hr hc (by unfold ccN;omega)]
    exact ⟨h1,h2⟩

theorem ccD_card (k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r)
    (hc : Nat.Coprime k (ccN k r)) : (ccD k r).card=r-1 := by
  rw [ccD_image k r hk hr hc,Finset.card_image_of_injOn,Nat.card_Ico]
  intro a ha b hb he
  have H := congrArg (ccPhys k r) he
  have ha' := (Finset.mem_Ico.mp ha).2
  have hb' := (Finset.mem_Ico.mp hb).2
  rw [cc_phys_unphys k r a hr hc (by unfold ccN;omega),
      cc_phys_unphys k r b hr hc (by unfold ccN;omega)] at H
  exact H

theorem ccD_no_next (k r d : ℕ) (_hk : 3 ≤ k) (hr : 2 ≤ r) (hle : r ≤ k+1)
    (hd : d∈ccD k r) : d+1∉ccD k r := by
  obtain ⟨hd1,hd2,ha,hb⟩ := (ccD_mem k r d).mp hd
  intro H
  have H' := (ccD_mem k r (d+1)).mp H
  have hK : ccPhys k r 1=k := by unfold ccPhys ccN; simp [Nat.mod_eq_of_lt (by omega : k<k+r)]
  rw [cc_phys_add,hK,Nat.mod_eq_of_lt (by unfold ccN;omega)] at H'
  omega

theorem ccD_symm (k r d : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r)
    (hd : d∈ccD k r) : ccN k r-1-d∈ccD k r := by
  obtain ⟨hd1,hd2,ha,hb⟩ := (ccD_mem k r d).mp hd
  have e : d+(ccN k r-1-d)=ccN k r-1 := by omega
  have H := cc_phys_add k r d (ccN k r-1-d)
  rw [e,cc_phys_last k r hk hr] at H
  have hlt := cc_phys_lt k r (ccN k r-1-d) hr
  have hlt0 := cc_phys_lt k r d hr
  have hsum : ccPhys k r d+ccPhys k r (ccN k r-1-d)<ccN k r+ccN k r := by omega
  have eqn : ccPhys k r (ccN k r-1-d)=r-ccPhys k r d := by
    by_cases h : ccPhys k r d+ccPhys k r (ccN k r-1-d)<ccN k r
    · rw [Nat.mod_eq_of_lt h] at H; omega
    · have hsub : ccN k r ≤ ccPhys k r d+ccPhys k r (ccN k r-1-d) := by omega
      have hlt' : ccPhys k r d+ccPhys k r (ccN k r-1-d)-ccN k r<ccN k r := by omega
      rw [Nat.mod_eq_sub_mod hsub,Nat.mod_eq_of_lt hlt'] at H
      unfold ccN at *
      omega
  rw [ccD_mem]
  exact ⟨by omega,by omega,by omega,by omega⟩

def ccCount (k r x : ℕ) : ℕ := ((ccD k r).filter (·<x)).card
def ccF (k r x : ℕ) : ℕ := x-ccCount k r x

theorem ccCount_le (k r x : ℕ) : ccCount k r x≤x := by
  unfold ccCount
  calc
    _ ≤ (Finset.range x).card := Finset.card_le_card (by intro a ha; exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
    _ = _ := Finset.card_range _

theorem ccCount_le_pred (k r x : ℕ) : ccCount k r x≤x-1 := by
  unfold ccCount
  calc
    _ ≤ (Finset.Ico 1 x).card := Finset.card_le_card (by
      intro a ha
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_Ico.mpr ⟨((ccD_mem k r a).mp h1).1,h2⟩)
    _ = _ := Nat.card_Ico _ _

theorem ccCount_succ (k r x : ℕ) :
    ccCount k r (x+1)=ccCount k r x+(if x∈ccD k r then 1 else 0) := by
  classical
  by_cases H : x∈ccD k r
  · have E : (ccD k r).filter (·<x+1)=insert x ((ccD k r).filter (·<x)) := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨hy,hyl⟩
        by_cases h : y=x
        · exact Or.inl h
        · exact Or.inr ⟨hy,by omega⟩
      · rintro (rfl|⟨hy,hyl⟩)
        · exact ⟨H,by omega⟩
        · exact ⟨hy,by omega⟩
    unfold ccCount
    rw [E,Finset.card_insert_of_notMem (by simp),ite_eq_left H]
  · have E : (ccD k r).filter (·<x+1)=(ccD k r).filter (·<x) := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hy,hyl⟩
        have h : y≠x := by rintro rfl; exact H hy
        exact ⟨hy,by omega⟩
      · rintro ⟨hy,hyl⟩
        exact ⟨hy,by omega⟩
    unfold ccCount
    rw [E,ite_eq_right H,Nat.add_zero]

theorem ccF_succ (k r x : ℕ) :
    ccF k r (x+1)=ccF k r x+(if x∈ccD k r then 0 else 1) := by
  have H := ccCount_succ k r x
  have L := ccCount_le k r x
  unfold ccF
  by_cases h : x∈ccD k r <;> simp [h] at H ⊢ <;> omega

theorem ccF_mono (k r : ℕ) : Monotone (ccF k r) := by
  apply monotone_nat_of_le_succ
  intro x
  rw [ccF_succ]
  omega

theorem ccF_one (k r : ℕ) : ccF k r 1=1 := by
  have H := ccCount_le_pred k r 1
  unfold ccF
  omega

theorem ccF_last (k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r)
    (hc : Nat.Coprime k (ccN k r)) : ccF k r (ccN k r-1)=k := by
  have E : (ccD k r).filter (·<ccN k r-1)=ccD k r := by
    ext x; simp only [Finset.mem_filter,and_iff_left_iff_imp]
    intro h; exact ((ccD_mem k r x).mp h).2.1
  unfold ccF ccCount
  rw [E,ccD_card k r hk hr hc]
  unfold ccN
  omega

theorem ccF_bounds (k r x : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r)
    (hc : Nat.Coprime k (ccN k r)) (hx : 1 ≤ x) (hxn : x<ccN k r) :
    1 ≤ ccF k r x ∧ ccF k r x ≤ k := by
  have H1 := ccF_mono k r hx
  have H2 := ccF_mono k r (show x≤ccN k r-1 by omega)
  rw [ccF_one] at H1
  rw [ccF_last k r hk hr hc] at H2
  exact ⟨H1,H2⟩

theorem ccF_span (k r x y : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r) (hle : r ≤ k+1)
    (he : ccF k r x=ccF k r y) : x≤y+1 ∧ y≤x+1 := by
  have strict (a : ℕ) : ccF k r a<ccF k r (a+2) := by
    rw [show a+2=a+1+1 by omega,ccF_succ,ccF_succ]
    by_cases H : a∈ccD k r
    · have H' := ccD_no_next k r a hk hr hle H
      simp [H,H']
    · simp [H]
      omega
  constructor
  · by_contra! h
    have H := (strict y).trans_le (ccF_mono k r (show y+2≤x by omega))
    omega
  · by_contra! h
    have H := (strict x).trans_le (ccF_mono k r (show x+2≤y by omega))
    omega

theorem ccF_surj_aux (k r x j : ℕ) (hx : 1 ≤ x) (hj : 1 ≤ j) (hjx : j≤ccF k r x) :
    ∃ z, 1 ≤ z ∧ z≤x ∧ ccF k r z=j := by
  induction x, hx using Nat.le_induction with
  | base =>
      rw [ccF_one] at hjx
      exact ⟨1,by omega,by omega,by rw [ccF_one];omega⟩
  | succ x hx IH =>
      by_cases H : j≤ccF k r x
      · obtain ⟨z,h1,h2,h3⟩ := IH H
        exact ⟨z,h1,by omega,h3⟩
      · have E := ccF_succ k r x
        refine ⟨x+1,by omega,by omega,?_⟩
        split_ifs at E <;> omega

theorem ccF_surj (k r j : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r)
    (hc : Nat.Coprime k (ccN k r)) (hj : 1 ≤ j) (hjk : j≤k) :
    ∃ x, 1 ≤ x ∧ x<ccN k r ∧ ccF k r x=j := by
  have H : j≤ccF k r (ccN k r-1) := by rw [ccF_last k r hk hr hc];exact hjk
  obtain ⟨x,h1,h2,h3⟩ := ccF_surj_aux k r (ccN k r-1) j (by unfold ccN; omega) hj H
  exact ⟨x,h1,by unfold ccN at *;omega,h3⟩


theorem cc_phys_one (k r : ℕ) (hr : 2 ≤ r) : ccPhys k r 1=k := by
  unfold ccPhys ccN
  simp [Nat.mod_eq_of_lt (by omega : k<k+r)]

theorem cc_phys_succ (k r t : ℕ) (hr : 2 ≤ r) :
    ccPhys k r (t+1)=(ccPhys k r t+k)%ccN k r := by
  rw [cc_phys_add,cc_phys_one k r hr]

theorem cc_phys_zero (k r : ℕ) : ccPhys k r 0=0 := by simp [ccPhys]

theorem cc_s_good_small (k r j : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r) (_hrk : r<k)
    (hc : Nat.Coprime k (ccN k r)) (hj : 2 ≤ j) (hjk : j<k) :
    ∃ s, 1 ≤ s ∧ s<ccN k r ∧ ccF k r s=j ∧
      (ccPhys k r (s-1)<r ∨ 2*r < ccPhys k r (s-1)) := by
  obtain ⟨s,hs,hsn,hf⟩ := ccF_surj k r j (by omega) hr hc (by omega) hjk.le
  by_cases H : ccPhys k r (s-1)<r ∨ 2*r < ccPhys k r (s-1)
  · exact ⟨s,hs,hsn,hf,H⟩
  have E := cc_phys_succ k r (s-1) hr
  rw [Nat.sub_add_cancel hs] at E
  have h1 : ccPhys k r (s-1)+k≥ccN k r := by
    unfold ccN
    grind
  have h2 : ccPhys k r (s-1)+k-ccN k r<ccN k r := by
    have := cc_phys_lt k r (s-1) hr
    unfold ccN at *
    omega
  rw [Nat.mod_eq_sub_mod h1,Nat.mod_eq_of_lt h2] at E
  have hphys : ccPhys k r s=ccPhys k r (s-1)-r := by unfold ccN at *; omega
  have hpos : 1 ≤ ccPhys k r s := by
    by_contra! h
    have Z : ccPhys k r s=ccPhys k r 0 := by rw [cc_phys_zero];omega
    have hh := cc_phys_inj k r s 0 hr hc hsn (by unfold ccN;omega) Z
    omega
  have hlt : ccPhys k r s<r := by
    by_contra! h
    have hh : ccPhys k r s=r := by grind
    have Z : ccPhys k r s=ccPhys k r (ccN k r-1) := by
      rw [cc_phys_last k r (by omega) hr,hh]
    have hh' := cc_phys_inj k r s (ccN k r-1) hr hc hsn (by have := cc_phys_lt k r s hr;unfold ccN at *;omega) Z
    rw [hh',ccF_last k r (by omega) hr hc] at hf
    omega
  have hD := (ccD_mem_iff k r s (by omega) hr).2 ⟨hsn,hpos,hlt⟩
  have hs' := ((ccD_mem k r s).mp hD).2.1
  refine ⟨s+1,by omega,by omega,?_,Or.inl ?_⟩
  · rw [ccF_succ,ite_eq_left hD,Nat.add_zero,hf]
  · simpa using hlt

theorem cc_phys_penult_large (k : ℕ) (hk : 3 ≤ k) :
    ccPhys k (k+1) (ccN k (k+1)-2)=1 := by
  let r:=k+1
  have he : ccN k r-2+1=ccN k r-1 := by unfold ccN;omega
  have E := cc_phys_succ k r (ccN k r-2) (by omega)
  rw [he,cc_phys_last k r (by omega) (by omega)] at E
  have H := cc_phys_lt k r (ccN k r-2) (by omega)
  have hc : ccPhys k r (ccN k r-2)+k<ccN k r := by
    by_contra! hh
    have H' : ccPhys k r (ccN k r-2)+k-ccN k r<ccN k r := by unfold ccN at *;omega
    rw [Nat.mod_eq_sub_mod hh,Nat.mod_eq_of_lt H'] at E
    unfold ccN r at *
    omega
  rw [Nat.mod_eq_of_lt hc] at E
  dsimp [r] at *
  omega

theorem ccF_penult_large (k : ℕ) (hk : 3 ≤ k) (hc : Nat.Coprime k (ccN k (k+1))) :
    ccF k (k+1) (ccN k (k+1)-2)=k := by
  let r:=k+1
  have hn : ccN k r-2<ccN k r := by unfold ccN;omega
  have hp := cc_phys_penult_large k hk
  have hD : ccN k r-2∈ccD k r := (ccD_mem_iff k r _ (by omega) (by omega)).2
    ⟨hn,by simp [r,hp],by rw [show ccPhys k r (ccN k r-2)=1 from hp];omega⟩
  have H := ccF_succ k r (ccN k r-2)
  rw [ite_eq_left hD,Nat.add_zero,show ccN k r-2+1=ccN k r-1 by unfold ccN;omega,
      ccF_last k r (by omega) (by omega) hc] at H
  exact H.symm

theorem cc_phys_antepenult_large (k : ℕ) (hk : 3 ≤ k) :
    ccPhys k (k+1) (ccN k (k+1)-3)=k+2 := by
  let r:=k+1
  have he : ccN k r-3+1=ccN k r-2 := by unfold ccN;omega
  have E := cc_phys_succ k r (ccN k r-3) (by omega)
  rw [he,show ccPhys k r (ccN k r-2)=1 from cc_phys_penult_large k hk] at E
  have H := cc_phys_lt k r (ccN k r-3) (by omega)
  have hc : ccN k r≤ccPhys k r (ccN k r-3)+k := by
    by_contra! hh
    rw [Nat.mod_eq_of_lt hh] at E
    omega
  have H' : ccPhys k r (ccN k r-3)+k-ccN k r<ccN k r := by unfold ccN at *;omega
  rw [Nat.mod_eq_sub_mod hc,Nat.mod_eq_of_lt H'] at E
  unfold ccN r at *
  omega

end LSZTightCycles.ShortCycle
