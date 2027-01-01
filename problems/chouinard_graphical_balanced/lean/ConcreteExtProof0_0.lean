module
public import problems.chouinard_graphical_balanced.lean.ConcreteCheck
public import problems.chouinard_graphical_balanced.lean.ConcreteBatchProof
public import problems.chouinard_graphical_balanced.lean.ConcreteExt0_0

@[expose] public section
namespace Chouinard

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem extensionData_0_0_checked : (extensionData_0_0.toList).all (extensionEntryCheck 0) = true := by
  decide

end Chouinard
