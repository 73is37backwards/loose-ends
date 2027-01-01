module
public import problems.chouinard_graphical_balanced.lean.ExtensionFastWorld
@[expose] public section
open Finset
namespace Chouinard

abbrev ExtKey := Nat × (Fin 16 × Fin 16)

def extensionKeys (entries : List ExtEntry) : List ExtKey :=
  entries.map (fun e => (e.1,e.2.1))

def keysFor (keys : List ExtKey) (i : Nat) : List (Fin 16 × Fin 16) :=
  (keys.filter (fun e => e.1 == i)).map Prod.snd

theorem keysFor_projection (entries : List ExtEntry) (i : Nat) :
    (entries.filter (fun e => e.1 == i)).map (fun e => e.2.1) =
      keysFor (extensionKeys entries) i := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    simp only [extensionKeys,keysFor,List.map_cons,List.filter_cons] at ih ⊢
    split <;> simp_all

def compactParentCheck (r i : Nat) (keys : List ExtKey) : Bool :=
  let g := levelRaw r i
  decide ((rawGraph g).card = r) &&
  decide (rawBound g+2≤16) &&
  decide (keysFor keys i = expectedKeysSmall g)

theorem compactParentCheck_sound (r i : Nat) (entries : List ExtEntry) (keys : List ExtKey)
    (hkeys : extensionKeys entries = keys) (h : compactParentCheck r i keys = true) :
    extensionParentCheck r i entries = true := by
  apply extensionParentFastSmall_sound
  simp only [extensionParentFastSmall,keysFor_projection,hkeys]
  exact h

end Chouinard
