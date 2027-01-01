module
public import problems.chouinard_graphical_balanced.lean.Invariant
public import problems.chouinard_graphical_balanced.lean.Examples
public import Mathlib.Tactic
@[expose] public section
namespace Chouinard
open Finset

/-- The nontriviality conditions allow multiple block sizes but exclude each complete level. -/
structure NontrivialGraphicalDesign (n t lam : ℕ) (D : Finset (Graph n)) : Prop where
  strength : ∀ T : Graph n, T.card=t → (D.filter (T⊆·)).card=lam
  blockSize : ∀ B∈D, t<B.card ∧ B.card<n.choose 2
  incomplete : ∀ B∈D, ∃ C : Graph n, C.card=B.card ∧ C∉D
  invariant : ∀ p : Equiv.Perm (Fin n), ∀ B : Graph n, relabel p B∈D ↔ B∈D

end Chouinard
