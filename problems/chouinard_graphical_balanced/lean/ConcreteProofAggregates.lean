module
public import problems.chouinard_graphical_balanced.lean.ConcreteData
public import problems.chouinard_graphical_balanced.lean.ConcreteExtAggregates
public import problems.chouinard_graphical_balanced.lean.ConcreteProofs
public import Mathlib.Tactic
@[expose] public section
namespace Chouinard

theorem traceQ3_entries_checked (row : SparseRowData) (hm : row ∈ traceQ3.toList) :
    row.subsets.toList.all (rowEntryCheck row.graph) = true := by
  change row ∈ [] at hm
  simp at hm

theorem traceQ4_entries_checked (row : SparseRowData) (hm : row ∈ traceQ4.toList) :
    row.subsets.toList.all (rowEntryCheck row.graph) = true := by
  change row ∈ [traceQ4R0] at hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  subst row
  exact traceQ4R0_checked

theorem traceQ5_entries_checked (row : SparseRowData) (hm : row ∈ traceQ5.toList) :
    row.subsets.toList.all (rowEntryCheck row.graph) = true := by
  change row ∈ [traceQ5R0, traceQ5R1, traceQ5R2] at hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact traceQ5R0_checked
  · exact traceQ5R1_checked
  · exact traceQ5R2_checked

theorem traceQ6_entries_checked (row : SparseRowData) (hm : row ∈ traceQ6.toList) :
    row.subsets.toList.all (rowEntryCheck row.graph) = true := by
  change row ∈ [traceQ6R0, traceQ6R1, traceQ6R2, traceQ6R3, traceQ6R4, traceQ6R5, traceQ6R6] at hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact traceQ6R0_checked
  · exact traceQ6R1_checked
  · exact traceQ6R2_checked
  · exact traceQ6R3_checked
  · exact traceQ6R4_checked
  · exact traceQ6R5_checked
  · exact traceQ6R6_checked

theorem traceQ7_entries_checked (row : SparseRowData) (hm : row ∈ traceQ7.toList) :
    row.subsets.toList.all (rowEntryCheck row.graph) = true := by
  change row ∈ [traceQ7R0, traceQ7R1, traceQ7R2, traceQ7R3, traceQ7R4, traceQ7R5, traceQ7R6, traceQ7R7, traceQ7R8, traceQ7R9, traceQ7R10, traceQ7R11, traceQ7R12, traceQ7R13, traceQ7R14, traceQ7R15, traceQ7R16] at hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact traceQ7R0_checked
  · exact traceQ7R1_checked
  · exact traceQ7R2_checked
  · exact traceQ7R3_checked
  · exact traceQ7R4_checked
  · exact traceQ7R5_checked
  · exact traceQ7R6_checked
  · exact traceQ7R7_checked
  · exact traceQ7R8_checked
  · exact traceQ7R9_checked
  · exact traceQ7R10_checked
  · exact traceQ7R11_checked
  · exact traceQ7R12_checked
  · exact traceQ7R13_checked
  · exact traceQ7R14_checked
  · exact traceQ7R15_checked
  · exact traceQ7R16_checked

theorem traceQ8_entries_checked (row : SparseRowData) (hm : row ∈ traceQ8.toList) :
    row.subsets.toList.all (rowEntryCheck row.graph) = true := by
  change row ∈ [traceQ8R0, traceQ8R1, traceQ8R2, traceQ8R3, traceQ8R4, traceQ8R5, traceQ8R6, traceQ8R7, traceQ8R8, traceQ8R9, traceQ8R10, traceQ8R11, traceQ8R12, traceQ8R13, traceQ8R14, traceQ8R15, traceQ8R16, traceQ8R17, traceQ8R18, traceQ8R19, traceQ8R20, traceQ8R21, traceQ8R22, traceQ8R23, traceQ8R24, traceQ8R25, traceQ8R26, traceQ8R27, traceQ8R28, traceQ8R29, traceQ8R30, traceQ8R31, traceQ8R32, traceQ8R33, traceQ8R34, traceQ8R35, traceQ8R36, traceQ8R37, traceQ8R38, traceQ8R39, traceQ8R40] at hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact traceQ8R0_checked
  · exact traceQ8R1_checked
  · exact traceQ8R2_checked
  · exact traceQ8R3_checked
  · exact traceQ8R4_checked
  · exact traceQ8R5_checked
  · exact traceQ8R6_checked
  · exact traceQ8R7_checked
  · exact traceQ8R8_checked
  · exact traceQ8R9_checked
  · exact traceQ8R10_checked
  · exact traceQ8R11_checked
  · exact traceQ8R12_checked
  · exact traceQ8R13_checked
  · exact traceQ8R14_checked
  · exact traceQ8R15_checked
  · exact traceQ8R16_checked
  · exact traceQ8R17_checked
  · exact traceQ8R18_checked
  · exact traceQ8R19_checked
  · exact traceQ8R20_checked
  · exact traceQ8R21_checked
  · exact traceQ8R22_checked
  · exact traceQ8R23_checked
  · exact traceQ8R24_checked
  · exact traceQ8R25_checked
  · exact traceQ8R26_checked
  · exact traceQ8R27_checked
  · exact traceQ8R28_checked
  · exact traceQ8R29_checked
  · exact traceQ8R30_checked
  · exact traceQ8R31_checked
  · exact traceQ8R32_checked
  · exact traceQ8R33_checked
  · exact traceQ8R34_checked
  · exact traceQ8R35_checked
  · exact traceQ8R36_checked
  · exact traceQ8R37_checked
  · exact traceQ8R38_checked
  · exact traceQ8R39_checked
  · exact traceQ8R40_checked

end Chouinard
