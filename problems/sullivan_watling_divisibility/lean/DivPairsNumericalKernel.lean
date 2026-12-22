module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.List.Basic

@[expose] public section

namespace DivPairsKernel
def D : ℕ := 1000000000
def T : ℕ := 1000000
def eligible (skip q : ℕ) : Prop := 2 ≤ q ∧ (skip=0 ∨ q%skip≠0)
instance (skip q : ℕ) : Decidable (eligible skip q) := inferInstanceAs (Decidable (2≤q ∧ (skip=0 ∨ q%skip≠0)))
def W (m : ℕ) : ℕ := D/m - (D/(m+1)+1)
def phi (q : ℕ) : ℕ := ((List.range q).filter (fun r => r.gcd q = 1)).length

def row (M skip q : ℕ) : ℕ :=
  if eligible skip q then (T*phi q/q) * ((List.range (M/q)).map (fun i=>W (q*(i+1)))).sum else 0

def chunk (M skip start len : ℕ) : ℕ := ((List.range len).map fun i=>row M skip (start+i)).sum

end DivPairsKernel
