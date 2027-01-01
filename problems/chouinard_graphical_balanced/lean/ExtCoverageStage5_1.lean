module
public import problems.chouinard_graphical_balanced.lean.ExtensionCompactData
@[expose] public section
namespace Chouinard
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem extensionParent_5_4_checked : extensionParentCheck 5 4 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 4 _ _ compactKeys5_eq (by decide)
theorem extensionParent_5_5_checked : extensionParentCheck 5 5 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 5 _ _ compactKeys5_eq (by decide)
theorem extensionParent_5_6_checked : extensionParentCheck 5 6 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 6 _ _ compactKeys5_eq (by decide)
theorem extensionParent_5_7_checked : extensionParentCheck 5 7 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 7 _ _ compactKeys5_eq (by decide)
end Chouinard
