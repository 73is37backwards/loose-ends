module
public import problems.chouinard_graphical_balanced.lean.ConcreteTraceTypes

@[expose] public section
namespace Chouinard

def traceQ4R0 : SparseRowData := {
  graph := [(0, 1), (0, 2), (1, 2)]
  subsets := #[
  (3, 1, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
  (5, 1, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
  (6, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])
]
  kill := #[
  (2, 1)
]
}

end Chouinard
