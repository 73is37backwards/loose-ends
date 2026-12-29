module

public import problems.lew_compound_laplacian.lean.FermionEdges
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace LewEnergy
open Lew.Bits Lew.Fermion
open scoped BigOperators

/-- A configuration with exactly `h` holes can have at most `n-h` electrons on any
unmeasured subset. This needs no assumption on the wavefunction or measurements. -/
theorem sector_electron_budget {n h : ℕ} (x : Config n) (hx : weight x=h) (U : Finset (Fin n)) :
    (∑ i ∈ U, if x i=false then (1:ℝ) else 0) ≤ ((n-h : ℕ):ℝ) := by
  have hw := weight_comp_add x
  have H (i : Fin n) : (if x i=false then (1:ℕ) else 0) = (if comp x i then 1 else 0) := by cases a : x i <;> simp [comp,a]
  have he : (∑ i : Fin n, if x i=false then (1:ℕ) else 0) = n-h := by
    simp_rw [H]; change weight (comp x)=n-h; omega
  have hs : (∑ i ∈ U, if x i=false then (1:ℕ) else 0) ≤ n-h := by
    rw [← he]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
  exact_mod_cast hs

end LewEnergy

#print axioms LewEnergy.sector_electron_budget
