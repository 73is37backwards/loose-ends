# Oriented saturation of weighted directed triangles

**Source:** Vladimir Bošković and Balázs Keszegh, [arXiv:2610.18600v1](https://arxiv.org/abs/2610.18600v1) (2026), Section 3 and Question 4.4.

**Status:** Complete classification for independent blow-ups of the directed triangle, with all three part sizes at least two, plus a disjoint directed arc. This is not a classification for arbitrary oriented patterns.

Let $F$ have independent parts of sizes $a,b,c$, with all cross arcs oriented cyclically. The pattern is $F+e$, where $e$ is a disjoint arc. Copies need not be induced. A saturated host is $F+e$-free and creates a copy after adding either orientation of any missing adjacency.

| Part sizes, up to cyclic relabeling | Eventual minimum arcs |
| :--- | :--- |
| $(s,s,u)$ with $s-u\ge2$ | $3s^2$ |
| $(s,s,s-1)$ | $\binom{3s}{2}$ |
| $(2u,u,u)$ | $10u^2$ |
| Every other triple | $\Theta(n)$ |

For example, the third row with $u=2$ uses five independent pairs, with cross arcs following the regular tournament on five vertices. It saturates with 40 arcs. A copy of the pattern's eight-vertex triangle blow-up occupies four whole pairs: the first two consecutive pairs play its large class, and the extra arcs between those pairs are permitted by non-induced containment.

## Proof ideas

1. **Look at copies left by one insertion.** If the host has two isolates, for any active vertex there is a copy of $F$ avoiding it. The omitted active vertices form an independent set. Two overlapping copies lose vertices from just one class each.
2. **Track what moves.** If all three classes survive on the overlap, the partition is determined up to cyclic rotation. If one disappears, the surviving pair is a complete directed cut. Comparing the sizes decides which rotations can occur.
3. **Determine the active core.** Equal or all-distinct weights are impossible with two isolates. Two repeated high weights force three classes of size $s$. Two repeated low weights require the high weight to be twice the low weight, and the only resulting core has five independent parts with the regular five-vertex quotient.
4. **Take the minimum.** The listed cores furnish saturated examples. Beyond the explicit finite thresholds given in the paper, any competing host with at most that many arcs has two isolates, so its core forces the same count. The other cases have no such host, giving a linear lower bound and a matching order upper bound.

[Paper](paper.pdf) · [TeX source](paper.tex) · [Balanced tournament blow-ups](../oriented_tournament_blowup_saturation).

## Lean

| Declaration | What it checks |
| :--- | :--- |
| `OrientedBlowup.weighted_two_high_exact_all_labels` | Both exact values for two equal larger weights, in any cyclic placement. |
| `OrientedBlowup.weighted_two_low_exact_all_labels` | The exact value $10u^2$ when the largest weight is $2u$. |
| `OrientedBlowup.weighted_remaining_linear` | Upper and lower linear bounds for all remaining triples. |
| `OrientedBlowup.weight_patterns` | Every triple falls in one of the considered weight shapes. |

The theorems use literal saturation in both directions and include the corresponding finite thresholds.

```sh
lake build problems.oriented_weighted_triangle_saturation.lean.main
```

## Script

[check_weighted_triangle_witnesses.py](scripts/check_weighted_triangle_witnesses.py) checks five explicit constructions with two isolates. All 290 possible single-arc insertions succeed; a deliberately added internal arc in an independent-block construction is rejected. This tests examples, not the general lower bounds.

```sh
python3 scripts/check_weighted_triangle_witnesses.py
```

## Prior and independent work

Bošković and Keszegh establish the eventual bounded-or-linear dichotomy and give a finite search for arbitrary $F+e$. Their Claim 3.8 explains boundedness in the one-vertex deletion case and the five-vertex seed at weights $(2,1,1)$. The exact constants, core restrictions and the whole heavier family $(2u,u,u)$ are the contributions here. The balanced case was covered by the [balanced tournament result](../oriented_tournament_blowup_saturation). Searches by source identifier and unequal/weighted cyclic blow-up formulations did not reveal an earlier classification of these triples.
