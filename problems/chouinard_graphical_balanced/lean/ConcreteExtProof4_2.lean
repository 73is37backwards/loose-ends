module
public import problems.chouinard_graphical_balanced.lean.ConcreteCheck
public import problems.chouinard_graphical_balanced.lean.ConcreteBatchProof
public import problems.chouinard_graphical_balanced.lean.ConcreteExt4_2

@[expose] public section
namespace Chouinard

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem extensionData_4_2_checked : (extensionData_4_2.toList).all (extensionEntryCheck 4) = true := by
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    · decide

end Chouinard
