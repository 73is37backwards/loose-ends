module
public import problems.chouinard_graphical_balanced.lean.ConcreteLevels

@[expose] public section
namespace Chouinard

def extensionData_5_9 : Array (Nat × (Fin 16 × Fin 16) × Nat × RawPerm) := #[
  (25, (2, 6), 66, [1, 2, 5, 3, 4, 6, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
  (25, (3, 4), 63, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
  (25, (3, 6), 66, [1, 2, 3, 5, 4, 6, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
  (25, (4, 6), 66, [1, 2, 3, 4, 5, 6, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
  (25, (5, 6), 67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
  (25, (6, 7), 34, [2, 3, 4, 5, 6, 7, 0, 1, 8, 9, 10, 11, 12, 13, 14, 15])
]

end Chouinard
