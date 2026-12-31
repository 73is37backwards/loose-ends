module
public import problems.erdos_0983.lean.growth.SharpUpper
public import problems.erdos_0983.lean.growth.SharpLimits
public import problems.erdos_0983.lean.growth.GraphGadgets
@[expose] public section

namespace Erdos983Intermediate.Growth

/-- The graph construction discharges the finite two-label callback. -/
theorem verifiedTwoGraphConclusion (d l y r : ℕ) (_hl : 0<l)
    (hpay : 8*(4*l+2)*y≤r) (hy : 4*l+2≤y) : TwoGraphConclusion d l y r := by
  intro C V hend hpaths hE
  exact multigraph_sparse_gadgets C Nat.maxPrimeFac secondPrime V hend hpaths hE hpay hy

/-- The sharp upper engine is now fully proved, without an extra graph premise. -/
theorem verifiedSharpUpperEngine : SharpUpperEngine := by
  intro S Y t a C c ha hC hc hS hH hSL hsmall hY hYH hLH hYL ht hmert
  exact growth_sharp_upper_eventual_of_graph ha hC hc hS hH hSL hsmall hY hYH hLH hYL ht hmert verifiedTwoGraphConclusion

#print axioms verifiedTwoGraphConclusion
#print axioms verifiedSharpUpperEngine
end Erdos983Intermediate.Growth
