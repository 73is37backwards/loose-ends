module
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCGapSpec
@[expose] public section
namespace LSZTightCycles.ShortCycle

noncomputable def ccBaseFirstException (k r : ℕ) : List ℕ := (ccBaseWord k r).take (k-1)
noncomputable def ccBaseExteriorX (k r : ℕ) : List ℕ := (ccBaseWord k r).drop r
noncomputable def ccBaseMatchPrefix (k r s : ℕ) : List ℕ := (ccBaseWord k r).take (ccDist k r s-1)
noncomputable def ccBaseMatchSuffix (k r s : ℕ) : List ℕ := (ccBaseWord k r).drop (ccDist k r s)
noncomputable def ccBaseMatchLong (k r s : ℕ) : List ℕ :=
  if ccDist k r s-1 ≥ ccN k r-ccDist k r s-1 then ccBaseMatchPrefix k r s
  else ccBaseMatchSuffix k r s

noncomputable def ccCoprimeB (k r : ℕ) (s : ℕ→ℕ) : Finset (List ℕ) :=
  ccWordFamily (ccGood k r s) (fun j=>ccUWord k r (s j)) (fun j=>ccVWord k r (s j))
    (ccBaseWord k r) (ccBaseFirstException k r) (ccBaseExteriorX k r)
    (ccBaseMatchLong k r (s (k-1)))

theorem ccCoprimeB_card (k r : ℕ) (hk : 2≤k) (s : ℕ→ℕ) :
    (ccCoprimeB k r s).card≤2*k :=
  ccWordFamily_card k hk _ (ccGood_subset k r s) _ _ _ _ _ _

theorem ccCoprimeB_mem (k r : ℕ) (s : ℕ→ℕ) (W : List ℕ) :
    W ∈ ccCoprimeB k r s ↔
      (∃ j∈ccGood k r s, ccUWord k r (s j)=W) ∨
      (∃ j∈ccGood k r s, ccVWord k r (s j)=W) ∨
      W=ccBaseWord k r ∨ W=ccBaseFirstException k r ∨ W=ccBaseExteriorX k r ∨
        W=ccBaseMatchLong k r (s (k-1)) :=
  ccWordFamily_mem _ _ _ _ _ _ _ _

theorem ccBaseMatchLong_sublist (k r s : ℕ) :
    (ccBaseMatchLong k r s).Sublist (ccBaseWord k r) := by
  unfold ccBaseMatchLong ccBaseMatchPrefix ccBaseMatchSuffix
  split_ifs
  · exact List.take_sublist _ _
  · exact List.drop_sublist _ _

theorem ccBaseMatchLong_length (k r s : ℕ) (hk : 1321≤k) (hr : 2≤r)
    (hc : Nat.Coprime k (ccN k r)) (hs : 1≤ s) (hsn : s<ccN k r) :
    4*ccH k≤(ccBaseMatchLong k r s).length := by
  have H := (cc_params k hk).2.2.2.1
  have hL : 8*ccH k+2≤k := by omega
  have hd : ccDist k r s<ccN k r := cc_phys_lt k r s hr
  have hd0 := ccDist_pos k r s hr hc hs hsn
  unfold ccBaseMatchLong ccBaseMatchPrefix ccBaseMatchSuffix
  split_ifs with h
  · rw [List.length_take,ccBaseWord_length,min_eq_left (by omega)]
    unfold ccN at *
    omega
  · rw [List.length_drop,ccBaseWord_length]
    unfold ccN at *
    omega

theorem ccCoprimeB_spec (k r : ℕ) (hk : 1321≤k) (hr : 2≤r) (hle : r≤k+1)
    (hc : Nat.Coprime k (ccN k r)) (s : ℕ→ℕ)
    (hs : ∀ j∈Finset.Ico 2 k, 1≤ s j ∧ s j<ccN k r ∧ ccF k r (s j)=j) :
    ∀ W∈ccCoprimeB k r s,
      (∀ a∈W,1≤a ∧ a≤k) ∧ (∀ a,W.count a≤2) ∧ 4*ccH k≤W.length := by
  have hK : 3≤k := by omega
  have hBase := ccBaseWord_spec k r hK hr hle hc
  have hlarge := (cc_params k hk).2.2.2.1
  have hL : 8*ccH k+2≤k := by omega
  have aux (W : List ℕ) (hW : W.Sublist (ccBaseWord k r)) (hl : 4*ccH k≤W.length) :
      (∀ a∈W,1≤a ∧ a≤k) ∧ (∀ a,W.count a≤2) ∧ 4*ccH k≤W.length :=
    ⟨fun a ha=>hBase.1 a (hW.subset ha),fun a=>(List.Sublist.count_le a hW).trans (hBase.2 a),hl⟩
  intro W hW
  rcases (ccCoprimeB_mem k r s W).mp hW with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|rfl|rfl|rfl|rfl
  · have H := hs j (ccGood_subset k r s hj)
    have hspec := (cc_gap_word_spec k r (s j) hK hr hle hc H.1 H.2.1).1
    exact ⟨hspec.1,hspec.2,by rw [ccUWord_length]; exact (ccGood_bounds k r s hj).2.2.2⟩
  · have H := hs j (ccGood_subset k r s hj)
    have hspec := (cc_gap_word_spec k r (s j) hK hr hle hc H.1 H.2.1).2
    exact ⟨hspec.1,hspec.2,by rw [ccVWord_length]; exact (ccGood_bounds k r s hj).2.2.1⟩
  · apply aux _ (List.Sublist.refl _)
    rw [ccBaseWord_length]
    unfold ccN
    omega
  · apply aux _ (List.take_sublist _ _)
    rw [List.length_take,ccBaseWord_length,min_eq_left (by unfold ccN;omega)]
    omega
  · apply aux _ (List.drop_sublist _ _)
    rw [List.length_drop,ccBaseWord_length]
    unfold ccN
    omega
  · have H := hs (k-1) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    exact aux _ (ccBaseMatchLong_sublist k r _) (ccBaseMatchLong_length k r _ hk hr hc H.1 H.2.1)

end LSZTightCycles.ShortCycle
