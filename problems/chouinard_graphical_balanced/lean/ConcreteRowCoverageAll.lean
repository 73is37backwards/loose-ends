module
public import problems.chouinard_graphical_balanced.lean.ConcreteData
public import problems.chouinard_graphical_balanced.lean.FastConcreteCoverage4
public import problems.chouinard_graphical_balanced.lean.FastConcreteCoverage5
public import problems.chouinard_graphical_balanced.lean.FastConcreteCoverage6
public import problems.chouinard_graphical_balanced.lean.FastConcreteCoverage7
public import problems.chouinard_graphical_balanced.lean.FastConcreteCoverage8
@[expose] public section
namespace Chouinard
set_option maxHeartbeats 0
theorem trace_coverage_all (q : Nat) (hq : 3≤q) (hq' : q≤8) :
    (traceData[q-3]?.getD #[]).toList.all (rowCoverageCheck q) = true := by
  interval_cases q
  · decide
  · exact traceQ4_coverage_all
  · exact traceQ5_coverage_all
  · exact traceQ6_coverage_all
  · exact traceQ7_coverage_all
  · exact traceQ8_coverage_all
end Chouinard
