module
public import problems.chouinard_graphical_balanced.lean.ConcreteLevels

@[expose] public section
namespace Chouinard

structure SparseRowData where
  graph : RawGraph
  subsets : Array (Nat × Nat × RawPerm)
  kill : Array (Nat × Nat)


end Chouinard
