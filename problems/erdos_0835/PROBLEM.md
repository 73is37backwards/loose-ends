# Erdős #835: what is checked, and how

[Statement](https://www.erdosproblems.com/835) · [Results](notes/results.md) · [Prior work](notes/prior_work.md#prior-and-independent-work)

For $k>2$, property $P(k)$ says that the $k$-subsets of a $2k$-set can be colored with $k+1$ colors so that every $(k+1)$-subset sees all the colors. Erdős asked whether some $k>2$ has it. In Lean the question is `∃ k : ℕ, 2 < k ∧ Erdos835.Property k`. It remains open. The first undecided case is $k=16$.

This page records which partial results are checked in Lean, which have only a written proof, and what the scripts test. The cases $k=10,12$ are in the [paper](paper.pdf).

## Repair and distance

These results use all vertices of the graph and assume no symmetry. They are written up in the [repair paper](repair.pdf) and in an [archived paper on signed colorings](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_0835/stability.pdf).

### Checked in Lean

| Source | What is proved |
|---|---|
| [exceptional](lean/exceptional.lean) | For $k\ge32$ and $2k$ points, arbitrary integer weights with down sums one have either no exceptional entries or at least $2^{\lfloor k/32\rfloor}$ of them. The second conclusion of [the paper (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_0835/stability.pdf) on signed colorings is checked as Exceptional.signed_to_property. It concludes the original Property k given Signed k w and fewer than the threshold number of vertices carrying any negative coordinate. |
| [projection](lean/projection.lean) | Projection.exponential takes a local propagation rule as a hypothesis. The proof of Exceptional.exponential discharges that hypothesis using the integer equations. |
| [shortening](lean/shortening.lean) | For even $k\ge2$ and distinct omitted points, Property k is equivalent to the existence of a proper coloring of the remaining $(k-1)$-sets using $k+1$ colors. |
| [leave](lean/leave.lean) | A nonempty divisible family of fewer than $k(k-1)$ faces contains a boundary. A packing of deficiency below $k-1$ extends at admissible orders. Specializations cover 1,194 quintuples on 21 points and 35,357,656 blocks at k = 16. |
| [trade](lean/trade.lean) | For two distinct full systems at k = 16 or 18 on the same ordered point type, at least 66,368 or 360,504 blocks respectively of the first are missing from the second. The general estimate takes an explicit arithmetic bound on transversal counts. |

### Written proof only

The reconstruction from the median, the exponential repair theorem, the exact finite repair costs, the classification of maximal packings, the uniqueness of the shortened extension, the polynomial factor in the distance theorem and the refinement of the trade spectrum at $k=16$.

The repair theorem gives a sufficient condition for a solution, but we have no partial coloring that meets it. The results about full systems at $k=16$ or $18$ may have no instances, since no such system is known. When $k+1$ is prime the signed equations have integer solutions, so they cannot decide the problem alone.

### Scripts

These are small tests of steps of the proofs, not proofs. `check_completion.py` needs `z3-solver`; the others use only the standard library.

| Script | What it tests |
|---|---|
| [check_completion.py](scripts/check_completion.py) | Signed leaves with one negative face for $(k,n)=(3,5),(3,6),(4,6),(4,7)$; the 792 single exchanges in the Witt system on 12 points; 3,570 deletions in a large set of Steiner triple systems on nine points |
| [check_distance.py](scripts/check_distance.py) | Differences of systems at $k=2,4,6$, and two stronger row estimates that fail |
| [check_shortening.py](scripts/check_shortening.py) | 200 ordered pairs of omitted points in three systems, and the parity step for odd palettes up to 99 |
| [check_stability.py](scripts/check_stability.py) | 59,049 ternary rows on the pairs of five points, 96 signed perturbations on eight points, 6,561 medians and 40 reconstructions |

## Symmetries

These results restrict the permutations of the points that can preserve a solution. The written proofs are in an [archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_0835/symmetries.pdf).

### Checked in Lean

| Declaration in Erdos835 | Inputs and conclusion |
|---|---|
| `steiner_no_two_fixed` | Even k ≥ 4, a linearly ordered finite point type of size 2k, one S(k−1,k,2k), a permutation squaring to the identity that takes blocks to blocks. Its fixed set cannot have size two. An arbitrary finite set can be labeled in order. |
| `steiner_transversal` | For k ≥ 4 divisible by four, every perfect matching has a transversal in every such design. |
| `involution_fpf_even` | For even k ≥ 6, a coloring with the stated property, a point permutation and a compatible color map. If the permutation squares to the identity and is nonidentity, it fixes no point. The earlier theorem `fpf_involution_fixes_colors` then applies. |
| `symmetry_odd_order_mod_four` | For k ≥ 6 divisible by four, if the symmetry raised to 2m is the identity, its mth power already is. |
| `no_involution_normalizing_even` | For even k ≥ 6 and prime k+1, an involutory symmetry cannot normalize a point subgroup of order k+1. |
| `fixed_points_property` | Adjoin an invariant set of moved points of size k−s. If 1 ≤ s < e, with e fixed points, the fixed points support P(s). |
| `minimal_fixed_bound` | Given an even solution k ≥ 6 and no smaller solution above 2, the number e fixed by a symmetry of prime order p satisfies e ≤ p and, if even, e ≤ 4. |
| `orbit_descent`, `seven_fixed_descent` | For k = qm, q prime, m ≥ 1, all point orbits of size q, m+1 fixed colors and nonzero extension residue, obtain P(m). In particular, at k = 18 a symmetry made of twelve 3-cycles that fixes seven colors implies P(6), which Kramer–Mesner exclude (cited, not formalized). |

### Written proof only

If $k$ is the least solution, its symmetry group has order at most $k^2$; the proof needs $k$ to be the least one. At $k=16$ the order is at most 21. The proof uses the Feit–Thompson and Gorenstein–Walter theorems. Solutions without any symmetry are not excluded.

### Scripts

[completed_matching.py](scripts/completed_matching.py) goes through all perfect matchings of the known systems for $k=2,4,6$. Here $T$ counts the blocks that meet every pair of the matching once, and $I$ those that are unions of pairs.

| k | Matchings | Observed (T,I) | Design involutions with exactly two fixed points |
|---|---:|---|---:|
| 2 | 3 | (0,2), (2,0) | 2 |
| 4 | 105 | (2,0), (4,2), (8,6) | 0 |
| 6 | 10395 | (0,12), (8,4), (12,0) | 0 |

The table shows that two hypotheses are needed: at $k=6$ some matchings have no transversal, and at $k=2$ an involution can fix exactly two points.

[stabilizer_checks.py](scripts/stabilizer_checks.py) checks the arithmetic of the group argument: the prime table at $k=16$, fixed points up to $k=500$ and field degrees up to 100.

## Reproduction

From the root of the repository:

```sh
lake build
lake env lean .github/axioms.lean
for s in check_completion check_distance check_shortening check_stability completed_matching stabilizer_checks; do
  python3 problems/erdos_0835/scripts/$s.py
done
```

The listed declarations use only the axioms `propext`, `Classical.choice` and `Quot.sound`. `Property`, `IsSteiner` and the other definitions are local to the project; `Property` follows formal-conjectures.
