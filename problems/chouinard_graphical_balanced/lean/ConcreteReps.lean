module
public import problems.chouinard_graphical_balanced.lean.ExtCoverageFastAll
public import problems.chouinard_graphical_balanced.lean.ConcreteExtAggregates
@[expose] public section
namespace Chouinard
/-- Every graph with at most six edges on sixteen vertices is explicitly
equivalent by a vertex permutation to one of the checked representatives. -/
theorem all_reps_complete (r : Nat) (hr : r≤6) (G : Graph 16) (hG : G.card=r) :
    ∃ i<(levelAt r).size, ∃ p, relabel p G = repGraph r i :=
  concrete_reps_complete (fun r => (extensionData[r]?.getD #[]).toList)
    (by decide) extensionData_checked extensionParent_all r hr G hG
end Chouinard
