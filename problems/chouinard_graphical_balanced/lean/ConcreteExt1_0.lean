module
public import problems.chouinard_graphical_balanced.lean.ConcreteLevels

@[expose] public section
namespace Chouinard

def extensionData_1_0 : Array (Nat × (Fin 16 × Fin 16) × Nat × RawPerm) := #[
  (0, (0, 2), 1, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
  (0, (1, 2), 1, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
  (0, (2, 3), 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])
]

end Chouinard
