module
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace6_0
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace6_1

@[expose] public section
namespace Chouinard

def traceQ6Scale : Nat := 12

def traceQ6MatchingIds : Array Nat := #[
  0,
  1,
  2
]

def traceQ6 : Array SparseRowData := #[
  traceQ6R0,
  traceQ6R1,
  traceQ6R2,
  traceQ6R3,
  traceQ6R4,
  traceQ6R5,
  traceQ6R6
]

end Chouinard
