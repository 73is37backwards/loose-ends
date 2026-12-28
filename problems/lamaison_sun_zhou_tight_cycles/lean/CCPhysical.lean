module
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCWords
@[expose] public section
namespace LSZTightCycles.ShortCycle

open LSZTightCycles.GeneralCycle

theorem ccBlock_pair_phys (k r s : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r)
    (hc : Nat.Coprime k (ccN k r)) (hs : 1 ≤ s) (hsn : s<ccN k r)
    (i : Fin (ccN k r)) :
    rankPair k (ccBlockP k r s) i =
      if i.val=ccPhys k r (s-1) then (1,ccF k r s)
      else if i.val=r then (k,ccF k r s)
      else (ccDiag k r s i.val,ccDiag k r s i.val) := by
  let t:=ccUnphys k r i.val
  have ht : t<ccN k r := cc_unphys_lt k r _ hr
  have hi : (⟨ccPhys k r t,cc_phys_lt k r t hr⟩ : Fin (ccN k r))=i :=
    Fin.ext (cc_phys_unphys k r i.val hr hc i.isLt)
  have H := ccBlock_pair k r s t hk hr hc hs hsn ht
  rw [hi] at H
  have Hfirst : t=s-1 ↔ i.val=ccPhys k r (s-1) := by
    constructor
    · intro he
      have E := congrArg Fin.val hi
      change ccPhys k r t=i.val at E
      rw [he] at E
      exact E.symm
    · intro he
      change ccUnphys k r i.val=s-1
      rw [he,cc_unphys_phys k r (s-1) hr hc (by omega)]
  have Hlast : t=ccN k r-1 ↔ i.val=r := by
    constructor
    · intro he
      have E := congrArg Fin.val hi
      change ccPhys k r t=i.val at E
      rw [he,cc_phys_last k r (by omega) hr] at E
      exact E.symm
    · intro he
      change ccUnphys k r i.val=ccN k r-1
      rw [he]
      calc
        _ = ccUnphys k r (ccPhys k r (ccN k r-1)) := congrArg (ccUnphys k r) (cc_phys_last k r (by omega) hr).symm
        _ = _ := cc_unphys_phys k r _ hr hc (by have := i.isLt; unfold ccN at *;omega)
  rw [H]; simp only [Hfirst,Hlast]
  unfold ccDiag
  dsimp [t]
  by_cases h : i.val=ccPhys k r (s-1) <;> by_cases h' : i.val=r <;> by_cases h'' : ccUnphys k r i.val<s-1 <;> simp [h,h',h'']

noncomputable def ccBaseP (k r : ℕ) : ℕ→ℕ := reverseRank (ccN k r) (ccBlockP k r 1)

theorem ccBase_order (k r : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r)
    (hc : Nat.Coprime k (ccN k r)) : RankOrder (ccN k r) (ccBaseP k r) :=
  reverseRank_order (ccBlock_order k r 1 hr hc (by omega) (by unfold ccN;omega))

theorem ccBase_pair_phys (k r : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r)
    (hc : Nat.Coprime k (ccN k r)) (i : Fin (ccN k r)) :
    rankPair k (ccBaseP k r) i =
      if i.val=r then (1,k) else (ccBaseDiag k r i.val,ccBaseDiag k r i.val) := by
  unfold ccBaseP
  rw [rankPair_reverse hk (by unfold ccN;omega) (ccBlock_order k r 1 hr hc (by omega) (by unfold ccN;omega)),
    ccBlock_pair_phys k r 1 hk hr hc (by omega) (by unfold ccN;omega)]
  simp only [Nat.sub_self,cc_phys_zero,ccF_one]
  by_cases h : i.val=0
  · simp [h,show (0:ℕ)≠r by omega,reflectPair,ccBaseDiag,ccUnphys,ccF_one]
  · by_cases h' : i.val=r
    · simp [h',show r≠0 by omega,reflectPair]
    · simp [h,h',reflectPair,ccDiag,ccBaseDiag]

end LSZTightCycles.ShortCycle
