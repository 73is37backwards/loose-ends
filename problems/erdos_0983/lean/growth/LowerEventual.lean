module
public import problems.erdos_0983.lean.growth.LogGate
public import problems.erdos_0983.lean.Core
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real Finset
open scoped Topology BigOperators

/-- The arithmetic lower theorem once the eligible prime-product count has
been supplied. All combinatorial and numerical gates are verified here. -/
theorem hypergraph_lower_eventual {S X : ℕ→ℝ} {d r t : ℕ→ℕ}
    {P : ℕ→Finset ℕ} {E : ℕ→Finset (Finset ℕ)} {β θ ε α : ℝ}
    (hS : Tendsto S atTop atTop)
    (hSX : Tendsto (fun n => S n/X n) atTop (𝓝 0))
    (hX : Tendsto X atTop atTop)
    (hcount : ε+θ<1) (hmargin : ε+β+α<1)
    (hpos : ∀ᶠ n in atTop, 0<t n ∧ 0<(P n).card ∧ 0<(E n).card ∧ 1≤r n ∧ 2≤d n)
    (htEq : ∀ᶠ n in atTop, (t n:ℝ)=exp (X n-S n))
    (hMlog : ∀ᶠ n in atTop, log ((P n).card:ℝ)≤β*S n)
    (hE : ∀ᶠ n in atTop, X n-ε*S n≤log (((d n).factorial:ℝ)*(E n).card))
    (hF : ∀ᶠ n in atTop, log ((d n).factorial:ℝ)≤θ*S n)
    (hrate : ∀ᶠ n in atTop, (d n:ℝ)*log (r n:ℝ)≤α*S n)
    (hP : ∀ᶠ n in atTop, P n⊆n.primesLE)
    (hFamily : ∀ᶠ n in atTop, ∀ e∈E n,e⊆P n ∧ e.card=d n ∧ (∏ p∈e,p)≤n) :
    ∀ᶠ n in atTop, r n < f (n.primeCounting+t n) n := by
  have hnum := hypergraph_numeric_eventual hS hSX hX hcount hmargin hpos htEq hMlog hE hF hrate
  filter_upwards [hnum,hpos,hP,hFamily] with n hn hp hP hE
  exact hypergraph_product_lower hp.1 hp.2.2.2.2 (P n) (E n) hP hE hp.2.2.1 hn.1 hn.2

#print axioms hypergraph_lower_eventual
end Erdos983Intermediate.Growth
