module
public import problems.chouinard_graphical_balanced.lean.ConcreteTraceTypes
@[expose] public section
open Finset
namespace Chouinard
abbrev ExtEntry := Nat × (Fin 16 × Fin 16) × Nat × RawPerm
abbrev RowEntry := Nat × Nat × RawPerm

def levelAt (r : Nat) : Array RawGraph := levelsData[r]?.getD #[]
def levelRaw (r i : Nat) : RawGraph := (levelAt r)[i]?.getD []
def repGraph (r i : Nat) : Graph 16 := rawGraph (levelRaw r i)

def rawSubset (g : RawGraph) (mask : Nat) : RawGraph :=
  (g.zipIdx.filter (fun z => mask.testBit z.2)).map Prod.fst

def entryRank (g : RawGraph) (entry : RowEntry) : Nat :=
  (rawGraph (rawSubset g entry.1)).card

def extensionEntryCheck (r : Nat) (entry : ExtEntry) : Bool :=
  decide (entry.1 < (levelAt r).size) &&
  decide (entry.2.2.1 < (levelAt (r+1)).size) &&
  isoCheck (entry.2.1 :: levelRaw r entry.1)
    (levelRaw (r+1) entry.2.2.1) entry.2.2.2

def rowEntryCheck (g : RawGraph) (entry : RowEntry) : Bool :=
  decide (entry.2.1 < (levelAt (entryRank g entry)).size) &&
  isoCheck (rawSubset g entry.1) (levelRaw (entryRank g entry) entry.2.1) entry.2.2

theorem extensionEntryCheck_sound (r : Nat) (entry : ExtEntry)
    (h : extensionEntryCheck r entry = true) :
    entry.1 < (levelAt r).size ∧ entry.2.2.1 < (levelAt (r+1)).size ∧
    ∃ p, relabel p (rawGraph (entry.2.1 :: levelRaw r entry.1)) =
      repGraph (r+1) entry.2.2.1 := by
  simp only [extensionEntryCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,isoCheck_sound _ _ _ h.2⟩

theorem rowEntryCheck_sound (g : RawGraph) (entry : RowEntry)
    (h : rowEntryCheck g entry = true) :
    entry.2.1 < (levelAt (entryRank g entry)).size ∧
    ∃ p, relabel p (rawGraph (rawSubset g entry.1)) =
      repGraph (entryRank g entry) entry.2.1 := by
  simp only [rowEntryCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, isoCheck_sound _ _ _ h.2⟩
end Chouinard
