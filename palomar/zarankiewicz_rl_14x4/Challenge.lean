module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

/-!
# Problem 5.1 of Chen and Chen on recursive-line Zarankiewicz numbers

Z. Chen and Y. Chen, *Recursive-line Zarankiewicz numbers with four columns*, arXiv:2609.11093v2.
Problem 5.1 asks whether `z_RL(14, 4)` is 37 or 38. The rules are those of Section 2 of that paper,
from J. Löfberg and L. Qi, *Second order Zarankiewicz number*, arXiv:2608.30555v3.

A board assigns a natural number to every cell of an `m × 4` grid: 0 is a hole, 1 is a dot (a
one-edge), and a label at least 2 occurs exactly twice and marks the two cells of a two-edge.
The dots contain no `C₄` and their number is the maximum possible. `Derives` is the least closure
under the recursive rules, and `RW3` is the strengthened condition (RW3⁺): every two-edge is
identified, distinct edges are not identified, and any two distinct edges are certified orthogonal.

`zarankiewicz14`: the maximum number of edges of such a board with 14 rows is 37.
-/

@[expose] public section

namespace ZarankiewiczRL

abbrev Cell (m : ℕ) := Fin m × Fin 4
abbrev Board (m : ℕ) := Cell m → ℕ
variable {m : ℕ} (d : Board m)

/-- The cell in the row of `x` and the column of `y`. -/
def corner (x y : Cell m) : Cell m := (x.1, y.2)

/-- The cells are in a common row or column. -/
def Line (x y : Cell m) : Prop := x.1 = y.1 ∨ x.2 = y.2

/-- The cells `x` and `y` are the two cells of a two-edge. -/
def Pair (x y : Cell m) : Prop := 1 < d x ∧ d x = d y ∧ x ≠ y

instance (x y : Cell m) : Decidable (Pair d x y) := by unfold Pair; infer_instance

/-- The cells `x` and `y` belong to the same edge. -/
def Same (x y : Cell m) : Prop := x = y ∨ Pair d x y

instance (x y : Cell m) : Decidable (Same d x y) := by unfold Same; infer_instance

/-- Every label at least 2 that occurs, occurs exactly twice. -/
def Simple : Prop :=
  ∀ x, 1 < d x → (Finset.univ.filter fun y => d y = d x).card = 2

/-- No rectangle has four dots. -/
def C4Free : Prop :=
  ∀ (i j : Fin m) (a b : Fin 4), i ≠ j → a ≠ b →
    d (i,a) = 1 → d (i,b) = 1 → d (j,a) = 1 → d (j,b) ≠ 1

def dotCount : ℕ := (Finset.univ.filter fun x => d x = 1).card

/-- The number of dots is the maximum over all `C₄`-free boards. -/
def Limited : Prop := ∀ e : Board m, C4Free e → dotCount e ≤ dotCount d

/-- The prescribed fact for two cells: identification (`true`) or orthogonality (`false`). -/
def prescribed (d : Board m) (x y : Cell m) : Bool := decide (Same d x y)

/-- The least closure under the recursive rules. The tag `true` is identification and `false` is
orthogonality. -/
inductive Derives (d : Board m) : Bool → Cell m → Cell m → Prop where
  | refl {x : Cell m} : d x ≠ 0 → Derives d true x x
  | symm {b : Bool} {x y : Cell m} : Derives d b x y → Derives d b y x
  | trans {x y z : Cell m} :
      Derives d true x y → Derives d true y z → Derives d true x z
  | saturate {x y u v : Cell m} :
      Derives d true x u → Derives d true y v → Derives d false u v → Derives d false x y
  | line {x y : Cell m} : d x ≠ 0 → d y ≠ 0 → Line x y → Derives d (prescribed d x y) x y
  | empty {x y : Cell m} : d x ≠ 0 → d y ≠ 0 → ¬Line x y →
      (d (corner x y) = 0 ∨ d (corner y x) = 0) → Derives d (prescribed d x y) x y
  | rect {x y : Cell m} : d x ≠ 0 → d y ≠ 0 → ¬Line x y →
      Derives d (prescribed d (corner x y) (corner y x)) (corner x y) (corner y x) →
      Derives d (prescribed d x y) x y
  | block {x y : Cell m} : ¬Line x y → Pair d x y →
      Pair d (corner x y) (corner y x) → Derives d true x y

/-- All two-edges merge, distinct selected edges stay distinct, and for
each two different selected edges some representatives are orthogonal. -/
structure RW3 (d : Board m) : Prop where
  merged : ∀ {x y}, Pair d x y → Derives d true x y
  separate : ∀ {x y}, Derives d true x y → Same d x y
  orthogonal : ∀ {x y}, d x ≠ 0 → d y ≠ 0 → ¬Same d x y →
    ∃ u v, Same d x u ∧ Same d y v ∧ Derives d false u v

open Finset

/-- The labels of the two-edges. -/
def labels (d : Board m) : Finset ℕ :=
  (univ.filter fun q => d q > 1).image d

/-- The number of edges: the dots and the labels. -/
def distinctEdgeCount (d : Board m) : ℕ :=
  (univ.filter fun q => d q = 1).card + (labels d).card

/-- Attainment and maximality, phrased purely with distinct edge identifiers. -/
def PaperValue (m v : ℕ) : Prop :=
  (∃ d : Board m, Simple d ∧ C4Free d ∧ Limited d ∧ RW3 d ∧ distinctEdgeCount d = v) ∧
  (∀ d : Board m, Simple d → C4Free d → Limited d → RW3 d → distinctEdgeCount d ≤ v)

/-- `z_RL(14, 4) = 37`. -/
theorem zarankiewicz14 : PaperValue 14 37 := by
  sorry

end ZarankiewiczRL

end
