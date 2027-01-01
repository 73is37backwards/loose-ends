module
public import problems.chouinard_graphical_balanced.lean.FastCoverage
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace4
@[expose] public section
namespace Chouinard
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem traceQ4R0_coverage : rowCoverageCheck 4 traceQ4R0 = true := rowCoverageFast_sound 4 traceQ4R0 (by decide)
theorem traceQ4_coverage_all : traceQ4.toList.all (rowCoverageCheck 4) = true := by
  change ([traceQ4R0] : List SparseRowData).all (rowCoverageCheck 4) = true
  simp only [List.all_cons,List.all_nil,traceQ4R0_coverage,Bool.and_true]
theorem traceQ4_coverage_checked (row : SparseRowData) (hm : row ∈ traceQ4.toList) : rowCoverageCheck 4 row = true := List.all_eq_true.mp traceQ4_coverage_all row hm
end Chouinard
