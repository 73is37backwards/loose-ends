module
public import problems.chouinard_graphical_balanced.lean.FastCoverage
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace5
@[expose] public section
namespace Chouinard
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem traceQ5R0_coverage : rowCoverageCheck 5 traceQ5R0 = true := rowCoverageFast_sound 5 traceQ5R0 (by decide)
theorem traceQ5R1_coverage : rowCoverageCheck 5 traceQ5R1 = true := rowCoverageFast_sound 5 traceQ5R1 (by decide)
theorem traceQ5R2_coverage : rowCoverageCheck 5 traceQ5R2 = true := rowCoverageFast_sound 5 traceQ5R2 (by decide)
theorem traceQ5_coverage_all : traceQ5.toList.all (rowCoverageCheck 5) = true := by
  change ([traceQ5R0, traceQ5R1, traceQ5R2] : List SparseRowData).all (rowCoverageCheck 5) = true
  simp only [List.all_cons,List.all_nil,traceQ5R0_coverage, traceQ5R1_coverage, traceQ5R2_coverage,Bool.and_true]
theorem traceQ5_coverage_checked (row : SparseRowData) (hm : row ∈ traceQ5.toList) : rowCoverageCheck 5 row = true := List.all_eq_true.mp traceQ5_coverage_all row hm
end Chouinard
