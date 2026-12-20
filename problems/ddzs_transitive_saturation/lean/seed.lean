module

public import Std

/-! Basic definitions for transitive colourings of ordered triples. -/

@[expose] public section


/-! A colouring is queried only at strictly increasing triples of natural numbers
    whose entries are smaller than the order of the underlying vertex set. -/
namespace TransitiveSaturation
abbrev Coloring := Nat → Nat → Nat → Bool

def Tr (n : Nat) (C : Coloring) : Prop :=
  ∀ a b c d : Nat, a < b → b < c → c < d → d < n →
    C a b c = C b c d → C a b d = C a b c ∧ C a c d = C a b c

def Free5 (n : Nat) (C : Coloring) : Prop :=
  ∀ a b c d e : Nat, a < b → b < c → c < d → d < e → e < n →
    ¬ (C a b c = C b c d ∧ C b c d = C c d e)

def skip (g i : Nat) : Nat := if i < g then i else i+1

def EmbedsAt (n g : Nat) (A B : Coloring) : Prop :=
  ∀ a b c : Nat, a < b → b < c → c < n →
    B (skip g a) (skip g b) (skip g c) = A a b c

def Saturated5 (n : Nat) (C : Coloring) : Prop :=
  Tr n C ∧ Free5 n C ∧
  ∀ g, g ≤ n → ∀ D, EmbedsAt n g C D → Tr (n+1) D → ¬Free5 (n+1) D

end TransitiveSaturation
