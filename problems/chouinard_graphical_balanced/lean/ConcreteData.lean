module
public import problems.chouinard_graphical_balanced.lean.ConcreteExtensions
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace3
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace4
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace5
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace6
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace7
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace8

@[expose] public section
namespace Chouinard

def traceData : Array (Array SparseRowData) := #[traceQ3, traceQ4, traceQ5, traceQ6, traceQ7, traceQ8]
def traceMatchingIds : Array (Array Nat) := #[traceQ3MatchingIds, traceQ4MatchingIds, traceQ5MatchingIds, traceQ6MatchingIds, traceQ7MatchingIds, traceQ8MatchingIds]
def traceScale : Array Nat := #[traceQ3Scale, traceQ4Scale, traceQ5Scale, traceQ6Scale, traceQ7Scale, traceQ8Scale]

end Chouinard
