module
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Finset.Interval
public import Mathlib.Tactic.SplitIfs
@[expose] public section

namespace LSZTightCycles.ShortCycle


/-! Explicit rank words, with natural ranks numbered from one. -/

@[reducible] def width (m : ℕ) := 2*m-1
@[reducible] def orderSize (m : ℕ) := 2*m+1

@[reducible] def prevOne (n i : ℕ) : ℕ := if i=0 then n-1 else i-1
@[reducible] def prevTwo (n i : ℕ) : ℕ := if i=0 then n-2 else if i=1 then n-1 else i-2

@[reducible] def rankPair (m : ℕ) (P : ℕ → ℕ) (i : ℕ) : ℕ × ℕ :=
  let x := P i
  let y := P (prevOne (orderSize m) i)
  let z := P (prevTwo (orderSize m) i)
  (x - (if y<x then 1 else 0) - (if z<x then 1 else 0),
   z - (if x<z then 1 else 0) - (if y<z then 1 else 0))

@[reducible] def increasingRank (_m i : ℕ) : ℕ := i+1

@[reducible] def alternatingRank (m i : ℕ) : ℕ :=
  if i%2=0 then i/2+1 else m+2+i/2

@[reducible] def lowRank (m j i : ℕ) : ℕ :=
  if i < 2*j then
    if i%2=0 then i/2+1 else m+j-i/2
  else if i < 2*m then
    if i%2=0 then 2*m+1-(i/2-j) else m-(i/2-j)
  else m+j+1

@[reducible] def highRank (m j i : ℕ) : ℕ :=
  if i%2=0 then i/2+1 else
    if i/2 < j-m then m+2+i/2 else 2*m+1-(i/2-(j-m))

@[reducible] def diagPair (i : ℕ) := (i,i)

@[reducible] def ordinaryU (m : ℕ) : List ℕ := (List.range (width m)).map (·+1)

@[reducible] def pairWord (n : ℕ) (f g : ℕ → ℕ) : List ℕ :=
  (List.range (2*n)).map (fun i => if i%2=0 then f (i/2) else g (i/2))

@[reducible] def altSuffix (m : ℕ) : List ℕ :=
  pairWord (m-1) (fun i => m+1+i) (fun i => i+2)

@[reducible] def altMiddle (m : ℕ) : List ℕ :=
  pairWord (m-2) (fun i => m+1+i) (fun i => i+2)

@[reducible] def lowU (m j : ℕ) : List ℕ :=
  (m+j-1) :: pairWord (j-1) (fun i => i+1) (fun i => m+j-2-i)

@[reducible] def lowV (m j : ℕ) : List ℕ :=
  pairWord (m-j) (fun i => m-i) (fun i => width m-i)

@[reducible] def highU (m j : ℕ) : List ℕ :=
  pairWord (j-m) (fun i => m+i) (fun i => i+1)

@[reducible] def highV (m j : ℕ) : List ℕ :=
  (j-m+1) :: pairWord (m-(j-m)-1) (fun i => width m-i) (fun i => j-m+2+i)

@[reducible] def U (m j : ℕ) : List ℕ := if j<m then lowU m j else highU m j
@[reducible] def V (m j : ℕ) : List ℕ := if j<m then lowV m j else highV m j

@[reducible] def increasingTape (m : ℕ) : List (ℕ × ℕ) :=
  [(1,width m),(1,width m)] ++ (ordinaryU m).map diagPair

@[reducible] def alternatingTape (m : ℕ) : List (ℕ × ℕ) :=
  [(1,width m),(m,m),(1,1)] ++ (altSuffix m).map diagPair

@[reducible] def generalTape (m j : ℕ) : List (ℕ × ℕ) :=
  [(1,j)] ++ (U m j).map diagPair ++ [(width m,j)] ++ (V m j).map diagPair

@[reducible] def rankTape (m : ℕ) (P : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range (orderSize m)).map (rankPair m P)

@[simp] theorem pairWord_length (n : ℕ) (f g : ℕ→ℕ) :
    (pairWord n f g).length=2*n := by simp [pairWord]

theorem pairWord_get (n : ℕ) (f g : ℕ→ℕ) (i : ℕ) (hi : i<(pairWord n f g).length) :
    (pairWord n f g)[i] = if i%2=0 then f (i/2) else g (i/2) := by
  simp [pairWord]

theorem pairWord_mem {n x : ℕ} {f g : ℕ→ℕ} (hx : x∈pairWord n f g) :
    ∃ i<n, x=f i ∨ x=g i := by
  unfold pairWord at hx
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hx
  rw [List.mem_range] at hi
  refine ⟨i/2, by omega, ?_⟩
  split_ifs at he <;> simp_all

theorem pairWord_nodup (n : ℕ) (f g : ℕ→ℕ)
    (hf : ∀ i<n, ∀ j<n, f i=f j → i=j)
    (hg : ∀ i<n, ∀ j<n, g i=g j → i=j)
    (hd : ∀ i<n, ∀ j<n, f i≠g j) :
    (pairWord n f g).Nodup := by
  unfold pairWord
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj he
  rw [List.mem_range] at hi hj
  have hi' : i/2<n := by omega
  have hj' : j/2<n := by omega
  split_ifs at he with h₁ h₂ h₂
  · have := hf (i/2) hi' (j/2) hj' he
    omega
  · exact (hd (i/2) hi' (j/2) hj' he).elim
  · exact (hd (j/2) hj' (i/2) hi' he.symm).elim
  · have := hg (i/2) hi' (j/2) hj' he
    omega

@[simp] theorem ordinaryU_length (m : ℕ) : (ordinaryU m).length=width m := by simp [ordinaryU]
@[simp] theorem altSuffix_length (m : ℕ) : (altSuffix m).length=2*(m-1) := by simp [altSuffix]
@[simp] theorem altMiddle_length (m : ℕ) : (altMiddle m).length=2*(m-2) := by simp [altMiddle]
@[simp] theorem lowU_length (m j : ℕ) : (lowU m j).length=1+2*(j-1) := by simp [lowU]; omega
@[simp] theorem lowV_length (m j : ℕ) : (lowV m j).length=2*(m-j) := by simp [lowV]
@[simp] theorem highU_length (m j : ℕ) : (highU m j).length=2*(j-m) := by simp [highU]
@[simp] theorem highV_length (m j : ℕ) : (highV m j).length=1+2*(m-(j-m)-1) := by simp [highV]; omega

theorem ordinaryU_nodup (m : ℕ) : (ordinaryU m).Nodup := by
  unfold ordinaryU
  apply List.Nodup.map_on _ List.nodup_range
  intro i _ j _ h; omega

theorem altSuffix_nodup (m : ℕ) : (altSuffix m).Nodup := by
  unfold altSuffix
  apply pairWord_nodup <;> intro i hi j hj <;> omega

theorem altMiddle_nodup (m : ℕ) : (altMiddle m).Nodup := by
  unfold altMiddle
  apply pairWord_nodup <;> intro i hi j hj <;> omega

theorem lowU_nodup (m j : ℕ) (hj : 2≤j) (hjm : j<m) : (lowU m j).Nodup := by
  unfold lowU
  apply List.nodup_cons.mpr
  constructor
  · intro hm
    obtain ⟨i,hi,he|he⟩ := pairWord_mem hm <;> omega
  · apply pairWord_nodup <;> intro i hi j' hj' <;> omega

theorem lowV_nodup (m j : ℕ) (hj : 2≤j) (hjm : j<m) : (lowV m j).Nodup := by
  unfold lowV width
  apply pairWord_nodup <;> intro i hi j' hj' <;> omega

theorem highU_nodup (m j : ℕ) (hmj : m≤j) (hjk : j<width m) : (highU m j).Nodup := by
  unfold highU width at *
  apply pairWord_nodup <;> intro i hi j' hj' <;> omega

theorem highV_nodup (m j : ℕ) (hmj : m≤j) (hjk : j<width m) : (highV m j).Nodup := by
  have _hjk := hjk
  unfold highV width at *
  apply List.nodup_cons.mpr
  constructor
  · intro hm
    obtain ⟨i,hi,he|he⟩ := pairWord_mem hm <;> omega
  · apply pairWord_nodup <;> intro i hi j' hj' <;> omega

theorem U_nodup (m j : ℕ) (hj : 2≤j) (hjk : j<width m) : (U m j).Nodup := by
  unfold U
  split
  · exact lowU_nodup m j hj (by assumption)
  · exact highU_nodup m j (by omega) hjk

theorem V_nodup (m j : ℕ) (hj : 2≤j) (hjk : j<width m) : (V m j).Nodup := by
  unfold V
  split
  · exact lowV_nodup m j hj (by assumption)
  · exact highV_nodup m j (by omega) hjk

theorem ordinaryU_bounds (m x : ℕ) (hx : x∈ordinaryU m) : 1≤x ∧ x≤width m := by
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hx
  rw [List.mem_range] at hi
  omega

theorem altSuffix_bounds (m x : ℕ) (hx : x∈altSuffix m) : 1≤x ∧ x≤width m := by
  unfold altSuffix at hx
  obtain ⟨i,hi,he|he⟩ := pairWord_mem hx <;> unfold width <;> omega

theorem altMiddle_bounds (m x : ℕ) (hx : x∈altMiddle m) : 1≤x ∧ x≤width m := by
  unfold altMiddle at hx
  obtain ⟨i,hi,he|he⟩ := pairWord_mem hx <;> unfold width <;> omega

theorem U_bounds (m j x : ℕ) (hj : 2≤j) (hjk : j<width m) (hx : x∈U m j) : 1≤x ∧ x≤width m := by
  unfold U at hx
  unfold width at *
  split at hx
  · unfold lowU at hx
    rcases List.mem_cons.mp hx with he|he
    · omega
    · obtain ⟨i,hi,he|he⟩ := pairWord_mem he <;> omega
  · unfold highU at hx
    obtain ⟨i,hi,he|he⟩ := pairWord_mem hx <;> omega

theorem V_bounds (m j x : ℕ) (hj : 2≤j) (hjk : j<width m) (hx : x∈V m j) : 1≤x ∧ x≤width m := by
  unfold V at hx
  unfold width at *
  split at hx
  · unfold lowV width at hx
    obtain ⟨i,hi,he|he⟩ := pairWord_mem hx <;> omega
  · unfold highV width at hx
    rcases List.mem_cons.mp hx with he|he
    · omega
    · obtain ⟨i,hi,he|he⟩ := pairWord_mem he <;> omega

theorem V_contains_k (m j : ℕ) (hj : 2≤j) (hjk : j<width m) :
    width m∈V m j := by
  unfold V
  split
  · unfold lowV pairWord
    apply List.mem_map.mpr
    refine ⟨1,List.mem_range.mpr (by omega),?_⟩
    simp
  · rename_i h
    unfold highV pairWord
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨0,List.mem_range.mpr (by unfold width at hjk; omega),?_⟩
    simp

theorem altSuffix_eq (m : ℕ) (hm : 2≤m) :
    altSuffix m=altMiddle m ++ [width m,m] := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi h'
    have hlen : i<2*(m-1) := by simpa using hi
    rw [List.getElem_append]
    simp only [altMiddle_length]
    split_ifs with h
    · unfold altSuffix altMiddle
      rw [pairWord_get,pairWord_get]
    · have hcases : i=2*(m-2) ∨ i=2*(m-2)+1 := by omega
      unfold altSuffix
      rw [pairWord_get]
      rcases hcases with h'|h'
      · subst i
        simp
        unfold width; omega
      · subst i
        simp
        omega



end LSZTightCycles.ShortCycle
