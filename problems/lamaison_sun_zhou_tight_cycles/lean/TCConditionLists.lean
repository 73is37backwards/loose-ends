module
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCArithmetic
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCWordLists
@[expose] public section

namespace LSZTightCycles.ShortCycle

def goodIndices (m h : ℕ) : Finset ℕ :=
  Finset.Icc (h+1) (m-h) ∪ Finset.Icc (m+h) (2*m-h-1)

theorem mem_goodIndices (m h j : ℕ) (hh : 1≤h) :
    j∈goodIndices m h ↔ 2≤j ∧ j<width m ∧ 2*h≤(U m j).length ∧ 2*h≤(V m j).length := by
  simp only [goodIndices, Finset.mem_union, Finset.mem_Icc, U, V]
  split_ifs with hj
  · rw [lowU_length,lowV_length]
    unfold width
    omega
  · rw [highU_length,highV_length]
    unfold width
    omega

theorem goodIndices_card_general (m h : ℕ) (hh : 1≤h) (hm : 2*h≤m) :
    (goodIndices m h).card=2*m-4*h := by
  have hd : Disjoint (Finset.Icc (h+1) (m-h)) (Finset.Icc (m+h) (2*m-h-1)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_Icc] at hx hy
    omega
  unfold goodIndices
  rw [Finset.card_union_of_disjoint hd, Nat.card_Icc,Nat.card_Icc]
  omega

theorem goodIndices_card (m : ℕ) (hk : 601≤width m) :
    (goodIndices m (tcH (width m))).card=tcL (width m) := by
  have H := tc_params (width m) hk
  have hh : 1≤tcH (width m) := by unfold tcH; omega
  have hw : width m+1=2*m := by unfold width at hk ⊢; omega
  have h4 := H.2.2.2.1
  have hm : 2*tcH (width m)≤m := by omega
  rw [goodIndices_card_general m _ hh hm]
  omega

def candidateIndices (m : ℕ) : Finset ℕ := Finset.Icc 2 (width m-1)

def baseWords (m : ℕ) : Finset (List ℕ) :=
  insert (ordinaryU m) (insert (altSuffix m) (insert (altMiddle m)
    ((candidateIndices m).image (U m) ∪ (candidateIndices m).image (V m))))

def baseLongWords (m h : ℕ) : Finset (List ℕ) := (baseWords m).filter (fun W => 2*h ≤ W.length)

theorem baseWords_card (m : ℕ) (hm : 2≤m) :
    (baseWords m).card ≤ 2*width m-1 := by
  have hc : (candidateIndices m).card=width m-2 := by
    simp [candidateIndices,Nat.card_Icc]
    unfold width
    omega
  have hU := Finset.card_image_le (s:=candidateIndices m) (f:=U m)
  have hV := Finset.card_image_le (s:=candidateIndices m) (f:=V m)
  have hu := Finset.card_union_le ((candidateIndices m).image (U m)) ((candidateIndices m).image (V m))
  have h1 := Finset.card_insert_le (altMiddle m) ((candidateIndices m).image (U m) ∪ (candidateIndices m).image (V m))
  have h2 := Finset.card_insert_le (altSuffix m) (insert (altMiddle m) ((candidateIndices m).image (U m) ∪ (candidateIndices m).image (V m)))
  have h3 := Finset.card_insert_le (ordinaryU m) (insert (altSuffix m) (insert (altMiddle m)
    ((candidateIndices m).image (U m) ∪ (candidateIndices m).image (V m))))
  unfold baseWords
  unfold width at hc ⊢
  omega

theorem baseLongWords_card (m h : ℕ) (hm : 2≤m) :
    (baseLongWords m h).card ≤ 2*width m-1 :=
  (Finset.card_filter_le _ _).trans (baseWords_card m hm)

theorem baseWords_spec (m : ℕ) (hm : 2≤m) {W : List ℕ} (hW : W∈baseWords m) :
    W.Nodup ∧ ∀ x∈W, 1≤x ∧ x≤width m := by
  simp only [baseWords,Finset.mem_insert,Finset.mem_union,Finset.mem_image,candidateIndices,Finset.mem_Icc] at hW
  rcases hW with rfl|rfl|rfl|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · exact ⟨ordinaryU_nodup m,ordinaryU_bounds m⟩
  · exact ⟨altSuffix_nodup m,altSuffix_bounds m⟩
  · exact ⟨altMiddle_nodup m,altMiddle_bounds m⟩
  · have hj' : j<width m := by unfold width at *; omega
    exact ⟨U_nodup m j hj.1 hj',fun x hx=>U_bounds m j x hj.1 hj' hx⟩
  · have hj' : j<width m := by unfold width at *; omega
    exact ⟨V_nodup m j hj.1 hj',fun x hx=>V_bounds m j x hj.1 hj' hx⟩

theorem baseLongWords_U (m h j : ℕ) (hh : 1≤h) (hj : j∈goodIndices m h) :
    U m j∈baseLongWords m h := by
  obtain ⟨h1,h2,h3,_⟩ := (mem_goodIndices m h j hh).mp hj
  apply Finset.mem_filter.mpr
  refine ⟨?_,h3⟩
  simp only [baseWords,Finset.mem_insert,Finset.mem_union]
  right; right; right; left
  exact Finset.mem_image.mpr ⟨j,by simp [candidateIndices]; omega,rfl⟩

theorem baseLongWords_V (m h j : ℕ) (hh : 1≤h) (hj : j∈goodIndices m h) :
    V m j∈baseLongWords m h := by
  obtain ⟨h1,h2,_,h4⟩ := (mem_goodIndices m h j hh).mp hj
  apply Finset.mem_filter.mpr
  refine ⟨?_,h4⟩
  simp only [baseWords,Finset.mem_insert,Finset.mem_union]
  right; right; right; right
  exact Finset.mem_image.mpr ⟨j,by simp [candidateIndices]; omega,rfl⟩

theorem baseLongWords_special (m h : ℕ) (hm : 2≤m) (hlen : 2*h≤width m-3) :
    ordinaryU m∈baseLongWords m h ∧ altSuffix m∈baseLongWords m h ∧ altMiddle m∈baseLongWords m h := by
  simp only [baseLongWords,Finset.mem_filter,baseWords,Finset.mem_insert, true_or,or_true,true_and,
    ordinaryU_length,altSuffix_length,altMiddle_length]
  unfold width at *
  omega


end LSZTightCycles.ShortCycle
