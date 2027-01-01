module
public import problems.chouinard_graphical_balanced.lean.ExtensionCoverage
@[expose] public section
open Finset
namespace Chouinard

def expectedKeysSmall (g : RawGraph) : List (Fin 16 × Fin 16) :=
  (List.finRange 16).flatMap (fun a =>
    ((List.finRange 16).filter (fun b =>
      decide (normalPair (rawBound g) a b ∧ (a,b) ∉ g))).map
      (fun b => (a,b)))

def extensionParentFastSmall (r i : Nat) (entries : List ExtEntry) : Bool :=
  let g := levelRaw r i
  let keys := (entries.filter (fun e => e.1 == i)).map (fun e => e.2.1)
  decide ((rawGraph g).card = r) &&
  decide (rawBound g+2≤16) &&
  decide (keys=expectedKeysSmall g)

theorem extensionParentFastSmall_sound (r i : Nat) (entries : List ExtEntry)
    (h : extensionParentFastSmall r i entries = true) :
    extensionParentCheck r i entries = true := by
  simp only [extensionParentFastSmall,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [extensionParentCheck,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨h.1,?_⟩
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  split
  next hab =>
    rw [h.2,List.contains_eq_mem,decide_eq_true_eq]
    have hnot : (a,b) ∉ levelRaw r i := by
      intro hm
      apply hab.2
      have hh := ne_of_lt hab.1.1
      rw [rawGraph_cons a b hh,insert_eq_of_mem]
      simp only [rawGraph,List.mem_toFinset,List.mem_filterMap]
      exact ⟨(a,b),hm,by simp [rawEdge,hh]⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,
      decide_eq_true_eq.mpr ⟨hab.1,hnot⟩⟩,rfl⟩⟩
  next _ => rfl

end Chouinard
