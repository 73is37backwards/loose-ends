module
public import problems.chouinard_graphical_balanced.lean.ConcreteCheck
public import problems.chouinard_graphical_balanced.lean.Weighted
@[expose] public section
open Finset
namespace Chouinard

def rowTargets (row : SparseRowData) : List (Graph 16) :=
  row.subsets.toList.map (fun e => rawGraph (rawSubset row.graph e.1))

def rowCoverageCheck (q : Nat) (row : SparseRowData) : Bool :=
  decide ((rawGraph row.graph).card = q-1) &&
  decide (rowTargets row).Nodup &&
  decide ((rowTargets row).toFinset = Chouinard.Sharp.lower q (rawGraph row.graph))

theorem rowCoverage_sound (q : Nat) (row : SparseRowData)
    (h : rowCoverageCheck q row = true) :
    (rawGraph row.graph).card = q-1 ∧ (rowTargets row).Nodup ∧
    (rowTargets row).toFinset = Chouinard.Sharp.lower q (rawGraph row.graph) := by
  simp only [rowCoverageCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem row_sum {β : Type*} [AddCommMonoid β] (q : Nat) (row : SparseRowData)
    (F : Graph 16 → β) (hF : ∀ p G, F (relabel p G) = F G)
    (hcov : rowCoverageCheck q row = true)
    (hiso : row.subsets.toList.all (rowEntryCheck row.graph) = true) :
    ∑ T ∈ Chouinard.Sharp.lower q (rawGraph row.graph), F T =
      (row.subsets.toList.map (fun e => F (repGraph (entryRank row.graph e) e.2.1))).sum := by
  obtain ⟨_,hnd,heq⟩ := rowCoverage_sound q row hcov
  rw [← heq, List.sum_toFinset F hnd]
  unfold rowTargets
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  obtain ⟨_,p,hp⟩ := rowEntryCheck_sound row.graph e (List.all_eq_true.mp hiso e he)
  simp only [Function.comp_apply]
  rw [← hp,hF]

theorem row_rank (row : SparseRowData) (e : RowEntry)
    (h : rowEntryCheck row.graph e = true) :
    (repGraph (entryRank row.graph e) e.2.1).card = entryRank row.graph e := by
  obtain ⟨_,p,hp⟩ := rowEntryCheck_sound row.graph e h
  rw [← hp, relabel_eq_map,card_map]
  rfl

end Chouinard
