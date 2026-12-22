module

public import problems.zelinsky_ancestor_density.lean.Structure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

@[expose] public section

open Filter
open scoped Topology
namespace ZelinskyAncestor
open Finset
open ZelinskyPrimitive

noncomputable def descendantFinset (k X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter (Ancestor k)

noncomputable def oddAncestorFinset (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter (fun n => ∃ k, Odd k ∧ Ancestor k n)

noncomputable def exponentFinset (e X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter (fun n => Tau n ∧ n.factorization 2=e)

theorem odd_descendant_bound (k X : ℕ) (hk : Odd k) :
    (descendantFinset k X).card ≤ (oddAncestorFinset X).card := by
  apply card_le_card
  intro n hn
  have hh : n<X+1 ∧ Ancestor k n := by simpa [descendantFinset] using hn
  simpa [oddAncestorFinset] using (show n<X+1 ∧ ∃ k, Odd k ∧ Ancestor k n from ⟨hh.1,k,hk,hh.2⟩)

theorem even_descendant_bound (k X : ℕ) (hk : 2∣k) :
    (descendantFinset k X).card ≤ (exponentFinset (k.factorization 2) X).card := by
  apply card_le_card
  intro n hn
  have hh : n<X+1 ∧ Ancestor k n := by simpa [descendantFinset] using hn
  have hτ := (ancestor_tau hh.2).2
  have he := even_ancestor_exponent hh.2 hk
  simpa [exponentFinset] using (show n<X+1 ∧ Tau n ∧ n.factorization 2=k.factorization 2 from ⟨hh.1,hτ,he⟩)

end ZelinskyAncestor
