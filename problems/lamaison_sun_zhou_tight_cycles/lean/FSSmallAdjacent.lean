module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallList
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSChainLists
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle

/-- Two consecutive vertices in the absolute-order list. -/
def fsAdjacent (A : List ℕ) (x y : ℕ) : Prop := ∃ L R,A=L++x::y::R

theorem fsAdjacent.append_left {A : List ℕ} {x y : ℕ} (h : fsAdjacent A x y) (B : List ℕ) :
    fsAdjacent (B++A) x y := by
  obtain ⟨L,R,rfl⟩ := h
  exact ⟨B++L,R,by simp [List.append_assoc]⟩

theorem fsAdjacent.append_right {A : List ℕ} {x y : ℕ} (h : fsAdjacent A x y) (B : List ℕ) :
    fsAdjacent (A++B) x y := by
  obtain ⟨L,R,rfl⟩ := h
  exact ⟨L,R++B,by simp [List.append_assoc]⟩

theorem fsAdjacent.reverse {A : List ℕ} {x y : ℕ} (h : fsAdjacent A x y) :
    fsAdjacent A.reverse y x := by
  obtain ⟨L,R,rfl⟩ := h
  exact ⟨R.reverse,L.reverse,by simp [List.append_assoc]⟩

theorem fsAdjacent_getElem (A : List ℕ) (i : ℕ) (h : i+1 < A.length) :
    fsAdjacent A (A[i]'(by omega)) A[i+1] := by
  refine ⟨A.take i,A.drop (i+2),?_⟩
  calc
    A = A.take (i+2)++A.drop (i+2) := (List.take_append_drop (i+2) A).symm
    _ = _ := by
      rw [List.take_succ_eq_append_getElem h,List.take_succ_eq_append_getElem (by omega : i < A.length)]
      simp

theorem fsAdjacent_take (A : List ℕ) (i t : ℕ) (hi : i+1 < A.length) (ht : i+1 < t) :
    fsAdjacent (A.take t) (A[i]'(by omega)) A[i+1] := by
  have H := fsAdjacent_getElem (A.take t) i (by simp [List.length_take]; omega)
  simpa only [List.getElem_take] using H

theorem fsAdjacent_drop (A : List ℕ) (i t : ℕ) (hi : i+1 < A.length) (ht : t ≤ i) :
    fsAdjacent (A.drop t) (A[i]'(by omega)) A[i+1] := by
  have H := fsAdjacent_getElem (A.drop t) (i-t) (by simp [List.length_drop]; omega)
  have E : t+(i-t)=i := by omega
  have E' : t+(i-t+1)=i+1 := by omega
  simpa only [List.getElem_drop,E,E'] using H

theorem fsAdjacent_middle (A : List ℕ) (i s t : ℕ) (hi : i+1 < A.length)
    (hs : s  ≤  i) (ht : i+1 < t) :
    fsAdjacent ((A.drop s).take (t-s)) (A[i]'(by omega)) A[i+1] := by
  have H := fsAdjacent_take (A.drop s) (i-s) (t-s) (by simp [List.length_drop]; omega) (by omega)
  have E : s+(i-s)=i := by omega
  have E' : s+(i-s+1)=i+1 := by omega
  simpa only [List.getElem_drop,E,E'] using H

theorem fsAdjacent_insertTwo (F X Y : List ℕ) (i s t : ℕ) (hi : i+1 < F.length)
    (hs : i+1 ≠ s) (ht : i+1 ≠ t) :
    fsAdjacent (fsInsertTwo F X Y s t) (F[i]'(by omega)) F[i+1] := by
  unfold fsInsertTwo
  split_ifs with h
  · by_cases h1 : i+1 < s
    · exact ((((fsAdjacent_take F i s hi h1).append_right X).append_right ((F.drop s).take (t-s))).append_right Y).append_right (F.drop t)
    by_cases h2 : i+1 < t
    · exact (((fsAdjacent_middle F i s t hi (by omega) h2).append_left (F.take s++X)).append_right Y).append_right (F.drop t)
    · exact (fsAdjacent_drop F i t hi (by omega)).append_left (F.take s++X++(F.drop s).take (t-s)++Y)
  · by_cases h1 : i+1 < t
    · exact ((((fsAdjacent_take F i t hi h1).append_right Y).append_right ((F.drop t).take (s-t))).append_right X).append_right (F.drop s)
    by_cases h2 : i+1 < s
    · exact (((fsAdjacent_middle F i t s hi (by omega) h2).append_left (F.take t++Y)).append_right X).append_right (F.drop s)
    · exact (fsAdjacent_drop F i s hi (by omega)).append_left (F.take t++Y++(F.drop t).take (s-t)++X)

theorem fsAdjacent_hasIndex {F : List ℕ} {x y : ℕ} (h : fsAdjacent F x y) :
    ∃ q, q+1 < F.length ∧ F[q]?=some x ∧ F[q+1]?=some y := by
  obtain ⟨A,B,rfl⟩ := h
  refine ⟨A.length,by simp,?_,?_⟩
  · rw [List.getElem?_append_right (by omega : A.length ≤ A.length)]
    simp
  · rw [List.getElem?_append_right (by omega : A.length ≤ A.length+1)]
    simp

theorem fsAdjacent_rank {F : List ℕ} {x y : ℕ} (hn : F.Nodup) (h : fsAdjacent F x y) :
    fsRank F x+1=fsRank F y := by
  obtain ⟨A,B,rfl⟩ := h
  exact fsRank_adjacent hn

theorem fsAdjacent_segment {d N K c a m i : ℕ} (h : i+1 < m) :
    fsAdjacent (fsSegment d N K c a m) (fsChain d N K c a i) (fsChain d N K c a (i+1)) := by
  have H := fsAdjacent_getElem (fsSegment d N K c a m) i (by rw [fsSegment_length]; exact h)
  simpa only [fsSegment,List.getElem_map,List.getElem_range] using H

end LSZTightCycles.GeneralCycle
