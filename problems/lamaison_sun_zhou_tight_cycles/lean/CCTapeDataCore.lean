module
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCMainCore
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCExtraRealize
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCSpecialRealized
@[expose] public section
namespace LSZTightCycles.ShortCycle

open LSZTightCycles.GeneralCycle

/-- All rank-tape certificates are supplied by the actual cyclic vertex orders. -/
noncomputable def cc_tapeData_core (k r : ℕ) (hkbig : 1321≤k) (hr : 2≤r)
    (hcase : r<k ∨ r=k+1) (hc : Nat.Coprime k r)
    (hspecial : ∃ U V W : List ℕ, WordRealized (k+r) k ([(k,2)]++U.map diagPair++[(1,k)]++
      V.map diagPair++[(k-1,1)]++W.map diagPair)) :
    LSZTightCycles.GeneralCycle.CoprimeTapeData (k+r) k (ccH k) := by
  classical
  have hk : 3≤k := by omega
  have hle : r≤k+1 := by omega
  have hcn : Nat.Coprime k (ccN k r) := Nat.coprime_self_add_right.mpr hc
  let s := Classical.choose (cc_selected_exists k r hk hr hcase hcn)
  have hs := Classical.choose_spec (cc_selected_exists k r hk hr hcase hcn)
  change ∀ j ∈ Finset.Ico 2 k, 1≤ s j ∧ s j<ccN k r ∧ ccF k r (s j)=j ∧
      (r<k → ccPhys k r (s j-1)<r ∨ 2*r < ccPhys k r (s j-1)) ∧
      (r=k+1 → s j≤ccN k r-3) at hs
  have hs' : ∀ j ∈ Finset.Ico 2 k, 1≤ s j ∧ s j<ccN k r ∧ ccF k r (s j)=j :=
    fun j hj => ⟨(hs j hj).1,(hs j hj).2.1,(hs j hj).2.2.1⟩
  let J := ccGood k r s
  let B := ccCoprimeB k r s
  have hW0 : ccBaseWord k r∈B :=
    (ccCoprimeB_mem k r s _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hW1 : ccBaseFirstException k r∈B :=
    (ccCoprimeB_mem k r s _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hW2 : ccBaseExteriorX k r∈B :=
    (ccCoprimeB_mem k r s _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hW3 : ccBaseMatchLong k r (s (k-1))∈B :=
    (ccCoprimeB_mem k r s _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  refine ⟨B,J,ccCoprimeB_card k r (by omega) s,
    ccCoprimeB_spec k r hkbig hr hle hcn s hs',
    (ccGood_card k r hkbig hr hcn s hs').2,
    (fun j hj => ⟨(ccGood_bounds k r s hj).1,(ccGood_bounds k r s hj).2.1⟩),
    ?_,?_,?_,?_,?_,?_⟩
  · exact ⟨ccBaseWord k r,hW0,ccBase_realized k r hk hr hcn⟩
  · exact ⟨ccBaseFirstException k r,hW1,(ccBaseWord k r).drop k,
      ccBase_first_realized k r hk hr hcn⟩
  · exact ⟨(ccBaseWord k r).take (r-1),ccBaseExteriorX k r,hW2,
      ccBase_exteriorX_realized k r hk hr hcn⟩
  · have H := hs' (k-1) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    refine ⟨ccBaseMatchPrefix k r (s (k-1)),ccBaseMatchSuffix k r (s (k-1)),?_,
      ccBase_match_realized k r _ hk hr hcn H.1 H.2.1 H.2.2⟩
    unfold ccBaseMatchLong at hW3
    split_ifs at hW3
    · exact Or.inl hW3
    · exact Or.inr hW3
  · intro j hj hjk
    have H := hs j (Finset.mem_Ico.mpr ⟨hj,hjk⟩)
    refine ⟨ccUWord k r (s j),ccVWord k r (s j),?_,?_,?_⟩
    · have hreal := ccBlock_realized k r (s j) hk hr hcn H.1 H.2.1
      rw [H.2.2.1] at hreal
      have hdiag : LSZTightCycles.ShortCycle.diagPair = LSZTightCycles.GeneralCycle.diagPair := by funext a; rfl
      rw [hdiag] at hreal
      simpa [ccN,List.cons_append,List.append_assoc] using hreal
    · rcases hcase with hsmall | hlarge
      · exact ccV_contains_k_small k r (s j) hk hr hsmall hcn H.1 H.2.1 (H.2.2.2.1 hsmall)
      · have hv := ccV_contains_k_large k (s j) hk (by simpa [hlarge] using hcn)
          H.1 (by simpa [hlarge] using H.2.1) (by simpa [hlarge] using H.2.2.2.2 hlarge)
        simpa [←hlarge] using hv
    · intro hjJ
      exact ⟨(ccCoprimeB_mem k r s _).mpr (Or.inl ⟨j,hjJ,rfl⟩),
        (ccCoprimeB_mem k r s _).mpr (Or.inr (Or.inl ⟨j,hjJ,rfl⟩))⟩
  · exact hspecial

end LSZTightCycles.ShortCycle
