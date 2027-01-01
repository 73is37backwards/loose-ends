module
public import problems.chouinard_graphical_balanced.lean.ExtensionCompactData
@[expose] public section
namespace Chouinard
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem extensionParent_5_24_checked : extensionParentCheck 5 24 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 24 _ _ compactKeys5_eq (by decide)
theorem extensionParent_5_25_checked : extensionParentCheck 5 25 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 25 _ _ compactKeys5_eq (by decide)
end Chouinard
