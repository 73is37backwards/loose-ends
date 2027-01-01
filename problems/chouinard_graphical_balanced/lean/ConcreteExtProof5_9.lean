module
public import problems.chouinard_graphical_balanced.lean.ConcreteCheck
public import problems.chouinard_graphical_balanced.lean.ConcreteBatchProof
public import problems.chouinard_graphical_balanced.lean.ConcreteExt5_9

@[expose] public section
namespace Chouinard

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem extensionData_5_9_checked : (extensionData_5_9.toList).all (extensionEntryCheck 5) = true := by
  decide

end Chouinard
