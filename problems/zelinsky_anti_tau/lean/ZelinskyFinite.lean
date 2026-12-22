module

public import problems.zelinsky_anti_tau.lean.ZelinskyAnti

@[expose] public section

namespace Zelinsky

open Finset

theorem anti_mono : Monotone antiCount := by
  intro m n h
  apply card_le_card
  intro i hi
  simp only [mem_filter,mem_Icc] at *
  exact ⟨⟨hi.1.1,hi.1.2.trans h⟩,hi.2⟩

theorem ref_mono : Monotone refCount := by
  intro m n h
  apply card_le_card
  intro i hi
  simp only [mem_filter,mem_Icc] at *
  exact ⟨⟨hi.1.1,hi.1.2.trans h⟩,hi.2⟩

theorem compare_interval {a b n : ℕ} (ha : a≤n) (hb : n≤b)
    (h : refCount b < antiCount a) : refCount n < antiCount n :=
  lt_of_le_of_lt (ref_mono hb) (lt_of_lt_of_le h (anti_mono ha))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem finite_comparison (n : ℕ) (hn : 4≤n) (hN : n≤441) : refCount n < antiCount n := by
  by_cases h : n≤7
  · exact compare_interval hn h (by decide)
  by_cases h' : n≤11
  · exact compare_interval (a:=8) (by omega) h' (by decide)
  by_cases h'' : n≤17
  · exact compare_interval (a:=12) (by omega) h'' (by decide)
  by_cases h''' : n≤55
  · exact compare_interval (a:=18) (by omega) h''' (by decide)
  by_cases h4 : n≤227
  · exact compare_interval (a:=56) (by omega) h4 (by decide)
  · exact compare_interval (a:=228) (by omega) hN (by decide)

end Zelinsky
