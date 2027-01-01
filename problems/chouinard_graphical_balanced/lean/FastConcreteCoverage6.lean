module
public import problems.chouinard_graphical_balanced.lean.FastCoverage
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace6
@[expose] public section
namespace Chouinard
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem traceQ6R0_coverage : rowCoverageCheck 6 traceQ6R0 = true := rowCoverageFast_sound 6 traceQ6R0 (by decide)
theorem traceQ6R1_coverage : rowCoverageCheck 6 traceQ6R1 = true := rowCoverageFast_sound 6 traceQ6R1 (by decide)
theorem traceQ6R2_coverage : rowCoverageCheck 6 traceQ6R2 = true := rowCoverageFast_sound 6 traceQ6R2 (by decide)
theorem traceQ6R3_coverage : rowCoverageCheck 6 traceQ6R3 = true := rowCoverageFast_sound 6 traceQ6R3 (by decide)
theorem traceQ6R4_coverage : rowCoverageCheck 6 traceQ6R4 = true := rowCoverageFast_sound 6 traceQ6R4 (by decide)
theorem traceQ6R5_coverage : rowCoverageCheck 6 traceQ6R5 = true := rowCoverageFast_sound 6 traceQ6R5 (by decide)
theorem traceQ6R6_coverage : rowCoverageCheck 6 traceQ6R6 = true := rowCoverageFast_sound 6 traceQ6R6 (by decide)
theorem traceQ6_coverage_all : traceQ6.toList.all (rowCoverageCheck 6) = true := by
  change ([traceQ6R0, traceQ6R1, traceQ6R2, traceQ6R3, traceQ6R4, traceQ6R5, traceQ6R6] : List SparseRowData).all (rowCoverageCheck 6) = true
  simp only [List.all_cons,List.all_nil,traceQ6R0_coverage, traceQ6R1_coverage, traceQ6R2_coverage, traceQ6R3_coverage, traceQ6R4_coverage, traceQ6R5_coverage, traceQ6R6_coverage,Bool.and_true]
theorem traceQ6_coverage_checked (row : SparseRowData) (hm : row ∈ traceQ6.toList) : rowCoverageCheck 6 row = true := List.all_eq_true.mp traceQ6_coverage_all row hm
end Chouinard
