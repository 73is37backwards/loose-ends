module
public import problems.chouinard_graphical_balanced.lean.ExtensionFastWorld
public import problems.chouinard_graphical_balanced.lean.ConcreteExtensions
@[expose] public section
namespace Chouinard
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem extensionParent_0_0_checked : extensionParentCheck 0 0 (extensionData[0]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_0_all (i : Nat) (hi : i < (levelAt 0).size) : extensionParentCheck 0 i (extensionData[0]?.getD #[]).toList = true := by
  change i<1 at hi
  interval_cases i
  · exact extensionParent_0_0_checked
end Chouinard
