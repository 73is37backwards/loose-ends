module
public import problems.lew_compound_laplacian.lean.Assembly
public import problems.lew_compound_laplacian.lean.LewPinning
@[expose] public section

namespace LewSharpOrder
open Lew.Pinning
open scoped BigOperators

/-- Composition of the finite pinning theorem and the optimized scalar bound.
    The only pathwise premise still required is the graph energy estimate; the
    finite probability tree, covariance budget and signed-energy retention are
    theorems of LewPinning, not postulated here. -/
theorem wave_upper_from_scaled {Ω ι α : Type*} [Fintype Ω] [DecidableEq ι]
    (X : Ω → ι → Bool) (n : ℕ) (hn : 2 ≤ n) (f : Ω → ℝ)
    (u : Finset ι) (hu : u.card=n) (k : ℝ) (hk : 1 ≤ k)
    (hcount : ∀ x, ∑ i ∈ u, (if X x i=false then (1:ℝ) else 0) ≤ k)
    (T : Finset α) (a b : α → ι) (M : α → Ω → Ω → ℝ)
    (hab : ∀ i ∈ T, a i ≠ b i)
    (hM : ∀ i ∈ T, ∀ j, j ≠ a i → j ≠ b i → ∀ x y, X x j ≠ X y j → M i x y=0)
    (hpath : ∀ c : ℝ, 1 ≤ c → c^3=k → ∀ g z,
      (1/(4*c))*(∑ i ∈ T, masked (a i) (b i) (Wave.energy (M i)) g z)
        ≤ k+D (Wave.law X) g z+8*(1/(4*c))^3*k^2) :
    (∑ i ∈ T, masked (a i) (b i) (Wave.energy (M i)) f u) ≤ 25*k^(4/3 : ℝ) := by
  apply power_bound_of_cube k _ hk
  intro c hc hcube
  have hcpos : 0 < c := by linarith
  have hkn : 0 ≤ k := by linarith
  have hAn : 0 ≤ (9/2)*k*c := by positivity
  have hBn : 0 ≤ 4*c := by positivity
  have hpath' (g : Ω → ℝ) (z : Finset ι) :
      (∑ i ∈ T, masked (a i) (b i) (Wave.energy (M i)) g z)
        ≤ (9/2)*k*c+4*c*D (Wave.law X) g z :=
    optimize_scaled k c _ _ hcpos hcube (hpath c hc hcube g z)
  have h := wave_objective X n hn f u hu k ((9/2)*k*c) (4*c) hkn hAn hBn
    hcount T a b M hab hM hpath'
  linarith

end LewSharpOrder

#print axioms LewSharpOrder.wave_upper_from_scaled
