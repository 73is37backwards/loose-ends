# Oriented saturation of balanced blow-ups of prime tournaments

**Status: proved and checked in Lean 4.**

Replace every vertex of a prime tournament $Q$ by an independent set of $s$ vertices. Between two sets, orient every arc as in $Q$. Call the expanded graph $F$, and let $F+e$ mean $F$ together with a disjoint directed edge.

For $s\ge2$ and $q=|Q|\ge3$, we determine the saturation of $F+e$. The saturation number is the fewest arcs in a graph that avoids $F+e$ but creates it whenever either orientation of a missing pair is inserted. Copies are not induced.

* If a tournament $R$ on $q+1$ vertices has a copy of $Q$ as every vertex-deleted card, the saturation number is eventually $s^2\binom{q+1}{2}$.
* If no such $R$ exists, the saturation number grows linearly.

The proof identifies the active core of any saturated host with at least two isolated vertices. The missing adjacencies in that core partition it into independent sets of size $s$. Removing any one set reveals a copy of $F$, and the directions between the sets form exactly the tournament $R$. Conversely the blow-up of such an $R$, with isolated vertices appended, saturates. Two examples in the paper show that both alternatives occur.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)

## Lean

| File | Main statement |
| --- | --- |
| [`global_core.lean`](lean/global_core.lean) | `OrientedBlowup.core_classification_all`: the active core has the balanced multipartite structure for all $q\ge3$ and $s\ge2$. |
| [`size_universal.lean`](lean/size_universal.lean) and [`blocks_universal.lean`](lean/blocks_universal.lean) | The active core has exactly one extra class; the complement is a union of cliques. |
| [`main.lean`](lean/main.lean) | `OrientedBlowup.plus_copy_iff_embedding`: copies are ordinary arc embeddings. `OrientedBlowup.classified_literal_saturation`: exact eventual value or explicit linear bounds. |

Run `lake build problems.prime_tournament_blowup_saturation.lean.main` and `lake env lean .github/axioms.lean` from the repository root. Arc counts use a finset of ordered pairs, with no loops or opposite arcs. The two orientations of a missing pair are checked separately.

## Scripts

| Script | Verification |
| --- | --- |
| [`check_examples.py`](scripts/check_examples.py) | Enumerates completions of the Paley card, the five-vertex carousel, and the directed triangle, with a single-arc-reversal negative control. |

Run `python3 scripts/check_examples.py`. These checks illustrate the two cases; the proof does not depend on them.

## Prior and independent work

[Bošković and Keszegh, *Saturation and semisaturation of oriented graphs*](https://arxiv.org/abs/2610.18600v1), Lemma 1.5 gives the bounded-or-linear dichotomy and Section 3.1 treats tournament patterns and earlier constructions. This is a complete classification for the balanced prime-tournament blow-up family in the stated range, **not an answer to Question 4.4 for arbitrary oriented patterns**. Identification of a deletion-homogeneous tournament from its common card is due to [El-Issawi](https://www.persee.fr/doc/cras_0764-4442_1996_num_322_11_25928); the new result is the structure and exact saturation count of the blown-up hosts.

Searches by the source identifier, the question, and the blow-up and modular-decomposition formulations did not identify this exact classification in earlier work. This is not a priority guarantee.

For arbitrary tournament bases, including transitive and decomposable tournaments, see the [combined classification](../oriented_tournament_blowup_saturation).
