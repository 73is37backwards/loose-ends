module
public import problems.chouinard_graphical_balanced.lean.ExtensionFastWorld
public import problems.chouinard_graphical_balanced.lean.ConcreteExtensions
@[expose] public section
namespace Chouinard
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem extensionParent_1_0_checked : extensionParentCheck 1 0 (extensionData[1]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_1_all (i : Nat) (hi : i < (levelAt 1).size) : extensionParentCheck 1 i (extensionData[1]?.getD #[]).toList = true := by
  change i<1 at hi
  interval_cases i
  · exact extensionParent_1_0_checked
end Chouinard
