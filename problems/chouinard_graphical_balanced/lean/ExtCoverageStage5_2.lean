module
public import problems.chouinard_graphical_balanced.lean.ExtensionCompactData
@[expose] public section
namespace Chouinard
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem extensionParent_5_8_checked : extensionParentCheck 5 8 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 8 _ _ compactKeys5_eq (by decide)
theorem extensionParent_5_9_checked : extensionParentCheck 5 9 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 9 _ _ compactKeys5_eq (by decide)
theorem extensionParent_5_10_checked : extensionParentCheck 5 10 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 10 _ _ compactKeys5_eq (by decide)
theorem extensionParent_5_11_checked : extensionParentCheck 5 11 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 11 _ _ compactKeys5_eq (by decide)
end Chouinard
