module
public import problems.erdos_0983.lean.growth.AsymptoticLower
public import problems.erdos_0983.lean.growth.LowerLimit
public import problems.erdos_0983.lean.Lower
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

/-- For every constant below 1/4, the normalized logarithmic lower bound
holds eventually in the high-deficit regime. -/
theorem hypergraph_log_lower {S : ℕ→ℝ} {k : ℕ→ℕ} {a gam : ℝ}
    (ha : 0<a) (ha' : a<1/4) (hgam : 1<gam)
    (hSt : Tendsto S atTop atTop)
    (hSX : Tendsto (fun n=>S n/X n) atTop (𝓝 0))
    (hSL : Tendsto (fun n=>S n/L n) atTop atTop)
    (hg : ∀ᶠ n in atTop, gam*X n*L n≤S n^2)
    (hk : ∀ᶠ n in atTop, n.primeCounting<k n)
    (htEq : ∀ᶠ n in atTop, (excess n (k n):ℝ)=exp (X n-S n)) :
    ∀ᶠ n in atTop, a < log (f (k n) n:ℝ)/H S n := by
  obtain ⟨lam,η,ε,hlam,hη,hη',hε,hcount,hmargin⟩ := lower_parameter_choice ha ha' hgam
  have hr := hypergraph_exponential_lower (t:=fun n=>excess n (k n)) hlam (by linarith : 0<gam) hη hη' hε ha
    hcount hmargin hSt hSX hSL hg htEq
  apply lower_radius_normalized_eventual hSt
  filter_upwards [hr,hk] with n hn hk
  have heq : n.primeCounting+excess n (k n)=k n := by unfold excess; omega
  simpa [heq] using hn

#print axioms hypergraph_log_lower
end Erdos983Intermediate.Growth
