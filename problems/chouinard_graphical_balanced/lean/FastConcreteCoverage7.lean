module
public import problems.chouinard_graphical_balanced.lean.FastCoverage
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace7
@[expose] public section
namespace Chouinard
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem traceQ7R0_coverage : rowCoverageCheck 7 traceQ7R0 = true := rowCoverageFast_sound 7 traceQ7R0 (by decide)
theorem traceQ7R1_coverage : rowCoverageCheck 7 traceQ7R1 = true := rowCoverageFast_sound 7 traceQ7R1 (by decide)
theorem traceQ7R2_coverage : rowCoverageCheck 7 traceQ7R2 = true := rowCoverageFast_sound 7 traceQ7R2 (by decide)
theorem traceQ7R3_coverage : rowCoverageCheck 7 traceQ7R3 = true := rowCoverageFast_sound 7 traceQ7R3 (by decide)
theorem traceQ7R4_coverage : rowCoverageCheck 7 traceQ7R4 = true := rowCoverageFast_sound 7 traceQ7R4 (by decide)
theorem traceQ7R5_coverage : rowCoverageCheck 7 traceQ7R5 = true := rowCoverageFast_sound 7 traceQ7R5 (by decide)
theorem traceQ7R6_coverage : rowCoverageCheck 7 traceQ7R6 = true := rowCoverageFast_sound 7 traceQ7R6 (by decide)
theorem traceQ7R7_coverage : rowCoverageCheck 7 traceQ7R7 = true := rowCoverageFast_sound 7 traceQ7R7 (by decide)
theorem traceQ7R8_coverage : rowCoverageCheck 7 traceQ7R8 = true := rowCoverageFast_sound 7 traceQ7R8 (by decide)
theorem traceQ7R9_coverage : rowCoverageCheck 7 traceQ7R9 = true := rowCoverageFast_sound 7 traceQ7R9 (by decide)
theorem traceQ7R10_coverage : rowCoverageCheck 7 traceQ7R10 = true := rowCoverageFast_sound 7 traceQ7R10 (by decide)
theorem traceQ7R11_coverage : rowCoverageCheck 7 traceQ7R11 = true := rowCoverageFast_sound 7 traceQ7R11 (by decide)
theorem traceQ7R12_coverage : rowCoverageCheck 7 traceQ7R12 = true := rowCoverageFast_sound 7 traceQ7R12 (by decide)
theorem traceQ7R13_coverage : rowCoverageCheck 7 traceQ7R13 = true := rowCoverageFast_sound 7 traceQ7R13 (by decide)
theorem traceQ7R14_coverage : rowCoverageCheck 7 traceQ7R14 = true := rowCoverageFast_sound 7 traceQ7R14 (by decide)
theorem traceQ7R15_coverage : rowCoverageCheck 7 traceQ7R15 = true := rowCoverageFast_sound 7 traceQ7R15 (by decide)
theorem traceQ7R16_coverage : rowCoverageCheck 7 traceQ7R16 = true := rowCoverageFast_sound 7 traceQ7R16 (by decide)
theorem traceQ7_coverage_all : traceQ7.toList.all (rowCoverageCheck 7) = true := by
  change ([traceQ7R0, traceQ7R1, traceQ7R2, traceQ7R3, traceQ7R4, traceQ7R5, traceQ7R6, traceQ7R7, traceQ7R8, traceQ7R9, traceQ7R10, traceQ7R11, traceQ7R12, traceQ7R13, traceQ7R14, traceQ7R15, traceQ7R16] : List SparseRowData).all (rowCoverageCheck 7) = true
  simp only [List.all_cons,List.all_nil,traceQ7R0_coverage, traceQ7R1_coverage, traceQ7R2_coverage, traceQ7R3_coverage, traceQ7R4_coverage, traceQ7R5_coverage, traceQ7R6_coverage, traceQ7R7_coverage, traceQ7R8_coverage, traceQ7R9_coverage, traceQ7R10_coverage, traceQ7R11_coverage, traceQ7R12_coverage, traceQ7R13_coverage, traceQ7R14_coverage, traceQ7R15_coverage, traceQ7R16_coverage,Bool.and_true]
theorem traceQ7_coverage_checked (row : SparseRowData) (hm : row ∈ traceQ7.toList) : rowCoverageCheck 7 row = true := List.all_eq_true.mp traceQ7_coverage_all row hm
end Chouinard
