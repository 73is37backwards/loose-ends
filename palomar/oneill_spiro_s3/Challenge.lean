module

public import Mathlib.Data.Nat.Log

/-!
# Conjecture 2 of O'Neill and Spiro on the convex geometric pattern `S₃`

J. O'Neill and S. Spiro, *Saturation problems in convex geometric hypergraphs*,
European J. Combin. 110 (2023), 103702, arXiv:2109.09931. Conjecture 2 states that
`sat(n, S₃) = Θ(n log₂ n)`.

The vertices of a convex `n`-gon are `0, 1, ..., n - 1` in cyclic order. A triangle is written as
its increasing triple of vertices. Two triangles form `S₃` if they share exactly one vertex and
the sides opposite to it cross, that is, the four other vertices alternate between the triangles.
A family is saturated if it contains no `S₃` and adding any other triangle creates one.

* `linear_order_of_growth`: for `n ≥ 4` a saturated family has at least `n` triangles, and there
  is one with exactly `3n - 8`.
* `refutes_logarithmic_lower_bound`: for all `k` and `N` there are `n ≥ N` and a saturated family
  `H` with `k |H| < n ⌊log₂ n⌋`. So no lower bound `c n log₂ n` with `c > 0` holds for all large
  `n`, and the conjecture is false.
-/

@[expose] public section

namespace ConvexS3

/-- Three vertices. -/
abbrev Triple := Nat × Nat × Nat

/-- An increasing triple of vertices of the `n`-gon: a triangle. -/
def Valid (n : Nat) (t : Triple) : Prop :=
  t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n

/-- The triangle `t` consists of the vertex `r` and the opposite side `a`, `b`. -/
def Split (t : Triple) (r a b : Nat) : Prop :=
  t = (r,a,b) ∨ t = (a,r,b) ∨ t = (a,b,r)

/-- The orientation in which the first endpoint belongs to the first edge. -/
def Alternating (s t : Triple) : Prop :=
  ∃ r a b c d, a < b ∧ b < c ∧ c < d ∧ Split s r a c ∧ Split t r b d

/-- The triangles `s` and `t` form `S₃`. -/
def Pattern (s t : Triple) : Prop := Alternating s t ∨ Alternating t s

/-- `H` is an `S₃`-saturated family of triangles of the `n`-gon. -/
def Saturated (n : Nat) (H : List Triple) : Prop :=
  (∀ t ∈ H, Valid n t) ∧
  (∀ s ∈ H, ∀ t ∈ H, ¬ Pattern s t) ∧
  (∀ t, Valid n t → t ∉ H → ∃ s ∈ H, Pattern s t)

/-- The minimum size of a saturated family is between `n` and `3n - 8`. -/
theorem linear_order_of_growth {n : Nat} (hn : 4 ≤ n) :
    (∀ H, Saturated n H → n ≤ H.length) ∧
    ∃ H, H.Nodup ∧ Saturated n H ∧ H.length = 3*n-8 := by
  sorry

/-- No lower bound of order `n log₂ n` holds for all large `n`. -/
theorem refutes_logarithmic_lower_bound (k N : Nat) :
    ∃ n ≥ N, ∃ H, H.Nodup ∧ Saturated n H ∧ k * H.length < n * n.log2 := by
  sorry

end ConvexS3

end
