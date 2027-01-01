module
public import problems.chouinard_graphical_balanced.lean.LeastIndexLinear
public import problems.chouinard_graphical_balanced.lean.CertificateFinal
@[expose] public section
namespace Chouinard

/-- An explicit vertex cutoff for every positive index smaller than nine. -/
theorem no_small_index_large_graph {n t lam : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t lam D) (ht : 2≤t)
    (htN : t≤n.choose 2) (hlam : 0<lam) (hsmall : lam<9)
    (hn : max 16 (2*complementCapLinear lam)≤n) : False :=
  finite_obstruction_from_certificate finite_certificate des ht htN hlam hsmall
    ((Nat.le_max_left _ _).trans hn)
    (eventual_complement_le_index_linear des ht hlam ((Nat.le_max_right _ _).trans hn))

/-- Nine is the least positive index of a simple nontrivial graphical
t-wise balanced design family on arbitrarily many vertices, with t ≥ 2. -/
theorem least_unbounded_index :
    IsLeast {lam : ℕ | 0<lam ∧ UnboundedGraphicalDesigns lam} 9 :=
  least_index_from_certificate finite_certificate

end Chouinard
