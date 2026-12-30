module
public import problems.erdos_sarkozy_divisor_constant.lean.Core
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators

noncomputable def rho (a u : ℝ) : ℝ := exp (-2+a*u)
noncomputable def profileCum (a v : ℝ) : ℝ := (exp (-2+a*v)-exp (-2))/a
noncomputable def profileCount (n : ℕ) (v : ℝ) : ℕ := by
  classical
  exact (n.primeFactors.filter (fun p => ell p ≤ v*ell n)).card
noncomputable def profileR (a : ℝ) : ℝ := profileCum a 1
noncomputable def profileU (a : ℝ) : ℝ := (exp (a-2)*(a-1)+exp (-2))/a^2
noncomputable def ProfileSet (a ε : ℝ) : Set ℕ := {n |
  Squarefree n ∧ 0 < ell n ∧ (∀ p∈n.primeFactors, 3≤p) ∧
  |(n.primeFactors.card:ℝ)/ell n-profileR a|≤ε ∧
  |(∑ p∈n.primeFactors,ell p)/(ell n)^2-profileU a|≤ε}

end ErdosSarkozySharp
