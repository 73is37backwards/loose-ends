module
public import problems.chouinard_graphical_balanced.lean.ConcreteCheck
public import problems.chouinard_graphical_balanced.lean.ConcreteBatchProof
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace5_0

@[expose] public section
namespace Chouinard

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem traceQ5R0_checked : (traceQ5R0.subsets.toList).all (rowEntryCheck traceQ5R0.graph) = true := by
  decide

theorem traceQ5R1_checked : (traceQ5R1.subsets.toList).all (rowEntryCheck traceQ5R1.graph) = true := by
  decide

theorem traceQ5R2_checked : (traceQ5R2.subsets.toList).all (rowEntryCheck traceQ5R2.graph) = true := by
  decide

end Chouinard
