module
public import problems.chouinard_graphical_balanced.lean.ConcreteExtensions
public import problems.chouinard_graphical_balanced.lean.ConcreteExtProof0_0
public import problems.chouinard_graphical_balanced.lean.ConcreteExtProof1_0
public import problems.chouinard_graphical_balanced.lean.ConcreteExtProof2_0
public import problems.chouinard_graphical_balanced.lean.ConcreteExtProof3_0
public import problems.chouinard_graphical_balanced.lean.ConcreteExtProof4_0
public import problems.chouinard_graphical_balanced.lean.ConcreteExtProof4_1
public import problems.chouinard_graphical_balanced.lean.ConcreteExtProof4_2
public import problems.chouinard_graphical_balanced.lean.ConcreteExtProof5_0
public import problems.chouinard_graphical_balanced.lean.ConcreteExtProof5_1
public import problems.chouinard_graphical_balanced.lean.ConcreteExtProof5_2
public import problems.chouinard_graphical_balanced.lean.ConcreteExtProof5_3
public import problems.chouinard_graphical_balanced.lean.ConcreteExtProof5_4
public import problems.chouinard_graphical_balanced.lean.ConcreteExtProof5_5
public import problems.chouinard_graphical_balanced.lean.ConcreteExtProof5_6
public import problems.chouinard_graphical_balanced.lean.ConcreteExtProof5_7
public import problems.chouinard_graphical_balanced.lean.ConcreteExtProof5_8
public import problems.chouinard_graphical_balanced.lean.ConcreteExtProof5_9
public import Mathlib.Tactic

@[expose] public section
namespace Chouinard

theorem extensionData_checked (r : Nat) (hr : r < 6) :
    ((extensionData[r]?.getD #[]).toList).all (extensionEntryCheck r) = true := by
  interval_cases r
  · change ((extensionData_0_0).toList).all (extensionEntryCheck 0) = true
    exact extensionData_0_0_checked
  · change ((extensionData_1_0).toList).all (extensionEntryCheck 1) = true
    exact extensionData_1_0_checked
  · change ((extensionData_2_0).toList).all (extensionEntryCheck 2) = true
    exact extensionData_2_0_checked
  · change ((extensionData_3_0).toList).all (extensionEntryCheck 3) = true
    exact extensionData_3_0_checked
  · change ((extensionData_4_0 ++ extensionData_4_1 ++ extensionData_4_2).toList).all (extensionEntryCheck 4) = true
    simp only [Array.toList_append, List.all_append, extensionData_4_0_checked, extensionData_4_1_checked, extensionData_4_2_checked, Bool.and_true]
  · change ((extensionData_5_0 ++ extensionData_5_1 ++ extensionData_5_2 ++ extensionData_5_3 ++ extensionData_5_4 ++ extensionData_5_5 ++ extensionData_5_6 ++ extensionData_5_7 ++ extensionData_5_8 ++ extensionData_5_9).toList).all (extensionEntryCheck 5) = true
    simp only [Array.toList_append, List.all_append, extensionData_5_0_checked, extensionData_5_1_checked, extensionData_5_2_checked, extensionData_5_3_checked, extensionData_5_4_checked, extensionData_5_5_checked, extensionData_5_6_checked, extensionData_5_7_checked, extensionData_5_8_checked, extensionData_5_9_checked, Bool.and_true]


end Chouinard
