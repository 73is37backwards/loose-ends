# O’Neill–Spiro Question 1: opposite density gaps for two shared-chord patterns

[Jason O’Neill and Sam Spiro, *Saturation problems in convex geometric hypergraphs*](https://doi.org/10.1016/j.ejc.2023.103702), European Journal of Combinatorics 110 (2023), 103702. [Question 1 in §4](https://arxiv.org/html/2109.09931#S4); the patterns appear in Figure 1. The first arXiv version is dated 22 September 2021.

**Status:** Both branches answered negatively and checked in Lean 4.

## Statement and results

Take $n$ vertices in strictly convex position. The forbidden pattern $D_1$ consists of two triangles sharing a chord with their other vertices on opposite sides; $D_2$ puts their other vertices on the same side. A family is saturated if it avoids the pattern and adding any missing triangle creates a copy. The authors asked whether either minimum size is asymptotic to $n^2/6$.

- **$D_1$:** Every saturated family on $n\ge 10^{12}$ vertices has more than $(1/6+10^{-12})n^2$ triangles.
- **$D_2$:** For every positive integer $m$ there is a saturated family on $n=30m$ vertices with at most $(29/180)n^2$ triangles. The fixed gap below $1/6$ on this subsequence suffices to rule out the proposed asymptotic. The written proof counts $145m^2-15m$ triangles in the construction; the Lean theorem checks the stated upper bound.

Neither result determines the exact asymptotic constant or claims optimality of the bounds. This is separate from Conjectures 1 and 2 of the same paper.

## Proof sketch

1. Orient each triangle counterclockwise, marking the three ordered pairs it traverses. Two distinct triangles form $D_1$ if they mark opposite directions of a chord, and form $D_2$ if they mark the same direction.
2. **$D_1$:** The weight of a host triangle counts its marks whose reverse is already marked. The number of triangles of weight other than one is small if the family size is close to $n^2/6$. An active chord and an inactive chord crossing each other force a triangle of weight other than one; counting common crossings of long chords then bounds the number of inactive chords. Ordering vertices by which way their chord to a chosen vertex is marked, with cyclic order as the tiebreaker, forces every present triangle to contain an exceptional chord. Counting those chords and their repeated uses contradicts the assumed density.
3. **$D_2$:** Use a cyclic $30$-vertex template with five gap patterns. Its triangles never repeat a mark, and every triple has at least one marked direction. Replace the vertices by equal blocks. On three distinct blocks use addition modulo $m$ to lift every template mark without repetitions. Marks within a block are supplied by triangles using a designated helper block whose two gap directions are not in the template. The resulting family is saturated.

## Lean

The main theorems are in namespace `ConvexDiagonal`:

```lean
theorem oneill_spiro_question_1 :
    (¬ HasQuadraticSixth d1SatNum) ∧ (¬ HasQuadraticSixth d2SatNum)

theorem oneill_spiro_D1_gap {n : ℕ} (hn : 10^12 ≤ n)
    (H : Finset (Finset (Fin n))) (hs : D1Saturated H) :
    (1/6 + 1/1000000000000 : ℝ) * n^2 < H.card

theorem oneill_spiro_D2_subsequence (m : ℕ) (hm : 0 < m) :
    ∃ H : Finset (Finset (Fin (30*m))),
      D2Saturated H ∧ 180 * H.card ≤ 29 * (30*m)^2

theorem oneill_spiro_D2_not_asymptotic :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |(d2SatNum n : ℝ) / (n : ℝ)^2 - (1/6 : ℝ)| < ε)
```

The saturation predicates use finite families of unordered triangles and the cyclic order of the vertex set. The proofs use only `propext`, `Classical.choice` and `Quot.sound`. In particular, the template counts and the check that each triple has a marked direction are verified by kernel reduction.

| File | Contents |
|---|---|
| [local.lean](lean/local.lean) | Cyclic order, directed marks, literal $D_1$ saturation and the order from an anchor |
| [counts.lean](lean/counts.lean) | General incidence and two-step crossing counts |
| [incidence.lean](lean/incidence.lean), [shadow.lean](lean/shadow.lean) | Bounds on conflicts, bad triangles, and the number of active chords |
| [crossing.lean](lean/crossing.lean), [mixed.lean](lean/mixed.lean) | Common long-chord crossings and the bound on crossings of unlike activity |
| [anchor.lean](lean/anchor.lean) | Exceptional chords, repeated uses, and the resulting triangle count |
| [arithmetic.lean](lean/arithmetic.lean), [normalize.lean](lean/normalize.lean), [d1_finite_gap.lean](lean/d1_finite_gap.lean) | The quantitative $D_1$ contradiction |
| [d2_local.lean](lean/d2_local.lean), [d2_geometry.lean](lean/d2_geometry.lean) | Literal $D_2$ saturation and order on the blocks |
| [d2_base.lean](lean/d2_base.lean) | The $30$-vertex template and its completion and coverage rules |
| [d2_construction.lean](lean/d2_construction.lean) | The block construction and saturation |
| [d2_count.lean](lean/d2_count.lean) | Cardinality bound, order transport, and failure of asymptotic equality |
| [main.lean](lean/main.lean) | Entry point for both answers |

From the repository root, with the pinned Lean and Mathlib version 4.36.0:

```bash
lake exe cache get
lake build problems.oneill_spiro_diagonal.lean.main
lake env lean .github/axioms.lean
```

## Scripts

No external search script is needed to verify the result. The finite template checks are part of the Lean proof.

## Prior and independent work

O’Neill and Spiro give lower and upper coefficients $1/6$ and $1/4$ for $D_1$ (Proposition 4.7), and $1/12$ and $5/24$ for $D_2$ (Proposition 4.8), up to linear error terms. Their concluding Question 1 asks about the common asymptotic candidate $n^2/6$. A December 2026 search by arXiv identifier, title and terms for the two shared-chord patterns found no earlier resolution of this question; this is not a priority guarantee.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)
