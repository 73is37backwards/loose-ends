module
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace7_0
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace7_1
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace7_2
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace7_3
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace7_4

@[expose] public section
namespace Chouinard

def traceQ7Scale : Nat := 60

def traceQ7MatchingIds : Array Nat := #[
  0,
  1,
  2,
  5
]

def traceQ7 : Array SparseRowData := #[
  traceQ7R0,
  traceQ7R1,
  traceQ7R2,
  traceQ7R3,
  traceQ7R4,
  traceQ7R5,
  traceQ7R6,
  traceQ7R7,
  traceQ7R8,
  traceQ7R9,
  traceQ7R10,
  traceQ7R11,
  traceQ7R12,
  traceQ7R13,
  traceQ7R14,
  traceQ7R15,
  traceQ7R16
]

end Chouinard
