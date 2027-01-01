module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Tactic
@[expose] public section
namespace MarkovGap
open Polynomial Finset Filter Topology
open scoped BigOperators
noncomputable section

def Bounded (p : ℂ[X]) : Prop :=
  ∀ x : ℝ, x∈Set.Icc (-1) 1 → ‖p.eval (x:ℂ)‖≤1

def ZeroFree (p : ℂ[X]) (r : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖<r → p.eval z≠0

def joukowski (w : ℂ) : ℂ := (w+w⁻¹)/2

def liftPoly (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ k∈range (n+1), C (p.coeff k/(2:ℂ)^k) * X^(n-k) * (X^2+1)^k

abbrev cheb (j : ℕ) : ℂ[X] := Polynomial.Chebyshev.T ℂ (j:ℤ)

/-- Classical A. A. Markov inequality (real interval), extended to complex
coefficients by rotating the derivative at the evaluation point and taking
real parts. -/
def ClassicalMarkov : Prop :=
  ∀ n : ℕ, ∀ p : ℂ[X], p.natDegree≤n → Bounded p →
    ∀ x : ℝ, x∈Set.Icc (-1) 1 → ‖p.derivative.eval (x:ℂ)‖≤(n:ℝ)^2

theorem cheb_natDegree (j : ℕ) : (cheb j).natDegree=j := by
  simp [cheb,Polynomial.Chebyshev.natDegree_T]

end
end MarkovGap
