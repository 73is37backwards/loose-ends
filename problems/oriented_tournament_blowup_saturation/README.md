# Oriented saturation of balanced tournament blow-ups

**Source:** Vladimir Bošković and Balázs Keszegh, [arXiv:2610.18600v1](https://arxiv.org/abs/2610.18600v1) (2026), Question 4.4 and Section 3.

**Status:** Complete classification for balanced independent blow-ups of tournament bases. This includes decomposable bases and extends the [prime-base result](../prime_tournament_blowup_saturation). It does not answer Question 4.4 for arbitrary oriented graphs.

Replace the vertices of a tournament $Q$ on $q$ vertices by independent $s$-sets, with all arcs between sets oriented as in $Q$. Call the result $F$, and add a disjoint arc $e$. A host is saturated if it has no copy of $F+e$ and adding either direction of any missing adjacency creates one. Copies need not be induced. Assume $q,s\ge2$.

| Base $Q$ | Eventual minimum number of arcs |
| :--- | :--- |
| Transitive | $\binom{qs+1}{2}$ |
| Nontransitive, with a twin-free common-card completion | $s^2\binom{q+1}{2}$ |
| Nontransitive, without such a completion | $\Theta(n)$ |

The completion is a tournament on $q+1$ vertices in which deleting any vertex gives $Q$ up to isomorphism, and in which no pair has the same incidence to all other vertices. In particular a nontransitive base that is not strongly connected falls in the linear case.

## Proof ideas

1. **Use the isolates.** In a saturated host with two isolates, every active vertex can be avoided by a copy of $F$. Each complementary deletion set is independent. A clique-cover argument shows that all components of the missing-adjacency graph have at most $s$ vertices.
2. **Transitive bases.** The components and the possible deletion cuts leave a tournament on $qs+1$ active vertices as the minimum. When $q=2$, there is also a cyclic three-part core with $3s^2$ arcs, which is not optimal.
3. **Nontransitive bases.** Strong components and prime quotients identify coarse types in overlapping copies. Partial deletions cannot account for all neighbors of an outside vertex. This forces exactly one extra independent $s$-set and a quotient with the common-card property.
4. **Rule out twins.** Two twin parts would let a class split across them, leaving a disjoint arc. Conversely a twin-free common-card completion provides a saturated construction. If it does not exist, a saturated host has at most one isolate and a general construction supplies the matching linear order.

[Paper](paper.pdf) · [TeX source](paper.tex).

## Lean

| Declaration | What it checks |
| :--- | :--- |
| `OrientedBlowup.classified_transitive_literal_saturation` | Exact eventual minimum for every finite transitive tournament base. |
| `OrientedBlowup.nontransitive_core_size` | The sharp active-core size for nontransitive bases. |
| `OrientedBlowup.classified_nontransitive_literal_saturation` | The eventual exact minimum when the completion exists, and two-sided linear bounds otherwise. |

[Lean modules](lean). The finite thresholds are explicit in the statements. The short application of the completion criterion to non-strong bases is also explained in the paper.

```sh
lake build problems.oriented_tournament_blowup_saturation.lean.main
```

## Script

[check_all_tournament_blowup_examples.py](scripts/check_all_tournament_blowup_examples.py) independently checks the small transitive and cyclic cores, the two decomposable example decks, and a deliberately wrong variant that accepts a parent with twins. The exhaustive small-host checks include both orientations for every missing adjacency.

```sh
python3 scripts/check_all_tournament_blowup_examples.py
```

## Prior and independent work

Bošković and Keszegh give the general bounded-versus-linear dichotomy for patterns $F+e$, a finite search and the criterion when $F$ itself is a tournament. Their acyclic-pattern theorem already gives boundedness for transitive bases. The exact eventual transitive value and the common-card criterion for independent balanced blow-ups are the results proved here. The paper credits earlier work on deletion-homogeneous tournaments, including the reconstruction result used for one example. Searches by title, arXiv identifier, and related saturation, module and tournament-reconstruction terminology did not show an earlier classification of this same family.
