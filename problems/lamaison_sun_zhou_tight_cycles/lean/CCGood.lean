module
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCGoodAbstract
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCRanks
@[expose] public section

namespace LSZTightCycles.ShortCycle

def ccDist (k r s : ℕ) : ℕ := ccPhys k r s

theorem ccDist_eq (k r s : ℕ) (hr : 2≤r) (hs : 1≤ s) :
    ccDist k r s=(ccPhys k r (s-1)+ccN k r-r)%ccN k r := by
  have H := cc_phys_succ k r (s-1) hr
  rw [Nat.sub_add_cancel hs] at H
  unfold ccDist
  rw [H]
  unfold ccN
  congr 1
  omega

theorem ccDist_pos (k r s : ℕ) (hr : 2≤r) (hc : Nat.Coprime k (ccN k r))
    (hs : 1≤ s) (hsn : s<ccN k r) : 1≤ccDist k r s := by
  by_contra! h
  have H : ccPhys k r s=ccPhys k r 0 := by
    rw [cc_phys_zero]
    unfold ccDist at h
    omega
  have H' := cc_phys_inj k r s 0 hr hc hsn (by unfold ccN;omega) H
  omega

theorem cc_selected_exists (k r : ℕ) (hk : 3≤k) (hr : 2≤r)
    (hrange : r<k ∨ r=k+1) (hc : Nat.Coprime k (ccN k r)) :
    ∃ s : ℕ→ℕ, ∀ j ∈ Finset.Ico 2 k,
      1≤ s j ∧ s j<ccN k r ∧ ccF k r (s j)=j ∧
      (r<k → ccPhys k r (s j-1)<r ∨ 2*r < ccPhys k r (s j-1)) ∧
      (r=k+1 → s j≤ccN k r-3) := by
  classical
  have hex (j : ℕ) : ∃ x : ℕ, j∈Finset.Ico 2 k →
      1≤x ∧ x<ccN k r ∧ ccF k r x=j ∧
      (r<k → ccPhys k r (x-1)<r ∨ 2*r < ccPhys k r (x-1)) ∧
      (r=k+1 → x≤ccN k r-3) := by
    by_cases hj : j∈Finset.Ico 2 k
    · have hJ := Finset.mem_Ico.mp hj
      rcases hrange with hsmall | hlarge
      · obtain ⟨x,h1,h2,h3,h4⟩ := cc_s_good_small k r j hk hr hsmall hc hJ.1 hJ.2
        exact ⟨x, fun _ => ⟨h1,h2,h3,fun _ => h4,fun h => by omega⟩⟩
      · obtain ⟨x,h1,h2,h3⟩ := ccF_surj k r j (by omega) hr hc (by omega) (by omega)
        have h4 : x≤ccN k r-3 := by
          by_contra! h
          have hmono := ccF_mono k r (show ccN k r-2≤x by omega)
          have hpen : ccF k r (ccN k r-2)=k := by
            subst r
            exact ccF_penult_large k hk hc
          rw [hpen,h3] at hmono
          omega
        exact ⟨x, fun _ => ⟨h1,h2,h3,fun h => by omega,fun _ => h4⟩⟩
    · exact ⟨1,fun h => (hj h).elim⟩
  choose s hs using hex
  exact ⟨s,hs⟩

def ccGood (k r : ℕ) (s : ℕ→ℕ) : Finset ℕ :=
  ccGoodAbstract k (ccN k r) (ccH k) (fun j => ccDist k r (s j))

theorem ccGood_card (k r : ℕ) (hk : 1321≤k) (hr : 2≤r)
    (hc : Nat.Coprime k (ccN k r)) (s : ℕ→ℕ)
    (hs : ∀ j∈Finset.Ico 2 k, 1≤ s j ∧ s j<ccN k r ∧ ccF k r (s j)=j) :
    k-2-8*ccH k ≤ (ccGood k r s).card ∧ 21*k≤25*(ccGood k r s).card := by
  have hd : ∀ j∈Finset.Ico 2 k, 1≤ccDist k r (s j) ∧ ccDist k r (s j)<ccN k r := by
    intro j hj
    exact ⟨ccDist_pos k r (s j) hr hc (hs j hj).1 (hs j hj).2.1,
      cc_phys_lt k r (s j) hr⟩
  have hi : Set.InjOn (fun j => ccDist k r (s j)) (↑(Finset.Ico 2 k):Set ℕ) := by
    intro a ha b hb he
    have H := cc_phys_inj k r (s a) (s b) hr hc
      (hs a ha).2.1 (hs b hb).2.1 he
    have H' := congrArg (ccF k r) H
    rwa [(hs a ha).2.2,(hs b hb).2.2] at H'
  have H := ccGoodAbstract_card k (ccN k r) (ccH k) _ hd hi
  change k-2-8*ccH k ≤ (ccGood k r s).card at H
  exact ⟨H, (cc_params k hk).2.2.2.1.trans (Nat.mul_le_mul_left 25 H)⟩

theorem ccGood_bounds (k r : ℕ) (s : ℕ→ℕ) {j : ℕ} (hj : j∈ccGood k r s) :
    2≤j ∧ j<k ∧ 4*ccH k≤ccDist k r (s j)-1 ∧
      4*ccH k≤ccN k r-ccDist k r (s j)-1 := by
  have H := ccGoodAbstract_bounds k (ccN k r) (ccH k) _ hj
  exact ⟨H.1,H.2.1,by omega,by omega⟩

theorem ccGood_subset (k r : ℕ) (s : ℕ→ℕ) : ccGood k r s ⊆ Finset.Ico 2 k :=
  Finset.filter_subset _ _

theorem ccF_word_count (k r : ℕ) (hk : 3≤k) (hr : 2≤r) (hle : r≤k+1)
    (P : List ℕ) (hP : P.Nodup) : ∀ a, (P.map (ccF k r)).count a≤2 :=
  cc_count_map_two _ P hP (fun x _ y _ he => ccF_span k r x y hk hr hle he)

end LSZTightCycles.ShortCycle
