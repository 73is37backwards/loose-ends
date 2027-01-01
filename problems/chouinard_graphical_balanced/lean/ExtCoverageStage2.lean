module
public import problems.chouinard_graphical_balanced.lean.ExtensionFastWorld
public import problems.chouinard_graphical_balanced.lean.ConcreteExtensions
@[expose] public section
namespace Chouinard
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem extensionParent_2_0_checked : extensionParentCheck 2 0 (extensionData[2]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_2_1_checked : extensionParentCheck 2 1 (extensionData[2]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_2_all (i : Nat) (hi : i < (levelAt 2).size) : extensionParentCheck 2 i (extensionData[2]?.getD #[]).toList = true := by
  change i<2 at hi
  interval_cases i
  · exact extensionParent_2_0_checked
  · exact extensionParent_2_1_checked
end Chouinard
