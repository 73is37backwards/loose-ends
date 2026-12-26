# Technical notes: TxGraffiti Conjecture 3

[Problem overview](README.md)

TxGraffiti conjectured that every r-regular graph G with r ≥ 1 satisfies i(G) ≤ μ*(G). Here i is the independent domination number and μ* is the size of a smallest maximal matching, which equals the edge domination number γₑ ([Caro, Davila and Pepper, arXiv:1909.09093v1](https://arxiv.org/abs/1909.09093v1), 19 September 2019, Conjecture 1, p. 10; restated in [Davila, Brimkov and Pepper, arXiv:2507.17780](https://arxiv.org/abs/2507.17780), Conjecture 3). The 2019 paper's Question 1 about the weighted inequality also has a negative answer, since in positive regular degree the common degree factor cancels. The [formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2507.17780/3.lean) still bears an open tag, but the negation already had cubic Lean witnesses: [48 vertices, 4 October 2026](https://github.com/danielpuri1901/erdos-lean-formalization/blob/4d006aa2add6f41604be1d143adfc6a645394621/Solution.lean#L140) (linked by [upstream PR 7661](https://github.com/google-deepmind/formal-conjectures/pull/7661)) and [50 vertices, 27 November 2026](https://github.com/lefttosolve2/open-math-agents/pull/1190). Those declarations refute the conjecture at degree three; they do not state the uniform blow-up result.

For each integer $t\ge1$, the construction gives a $3t$-regular graph $G$ on $50t$ vertices with

$\mu^*(G)\le15t<16t=i(G).$

So the conjecture fails in every positive degree divisible by 3. Lean verifies the construction for all $t$.

## What was known

- The weaker inequality γ(G) ≤ γₑ(G) was conjectured by Baste, Fürst, Henning, Mohr and Rautenbach (Discrete Appl. Math. 2020). Gupta proved it for every Δ ≥ 7 ([arXiv:2608.22498](https://arxiv.org/abs/2608.22498)). That paper also notes that the TxGraffiti inequality is open for every Δ ≥ 3.
- A 50-vertex cubic graph with i = γ = 16 > 15 = γₑ was released in 2026 (Zenodo 10.5281/zenodo.21852504). [Afrasyab, arXiv:2609.10783](https://arxiv.org/abs/2609.10783) showed that γ = 16 for it too, so both conjectures fail for Δ = 3.
- Andrew Butz's [5 September 2026 manuscript](https://github.com/andrewbutz22-cosmic/cubic-domination-counterexamples/blob/524630ff9e66e57e0236b6040d5aa9956500f86d/counterexample_note.tex), Theorem 1 and the section on higher regularity, gives the uniform blow-up for every positive multiple of three. It also explicitly lists R6+R6. The [pinned data](https://github.com/andrewbutz22-cosmic/cubic-domination-counterexamples/blob/524630ff9e66e57e0236b6040d5aa9956500f86d/counterexamples.json) and the graph here agree by an explicit isomorphism (see below). The later [11 December 2026 candidate report](https://evidencepress.org/releases/domination-versus-maximal-matching/), Theorem 6.1, claims failures also for degrees 29, 32 and all degrees at least 35; that wider external computation has not been independently replayed here.
- A research log of 24 November 2026 ([mateososa48/regular-graph-domination](https://github.com/mateososa48/regular-graph-domination)) lists Δ = 4, 5, 6 as open, and the TxGraffiti inequality as unsettled for Δ ≥ 7.

## Independent formal verification

1. Every degree divisible by 3 (earlier Butz result). Let G be a cubic graph with i(G) > μ*(G). Replace each vertex by t pairwise non-adjacent twins, joining two copies whenever the original vertices are adjacent. The result is 3t-regular. A maximal independent set of the blow-up is a union of whole twin classes, so i multiplies by t. A matching of size μ*(G) lifts to a maximal matching of size t·μ*(G). Hence i − μ* ≥ t.

   For t ≥ 3 this gives Δ-regular graphs with Δ ≥ 9 where i > γₑ, although γ ≤ γₑ holds there by Gupta's theorem. The two conjectures therefore separate in every degree 9, 12, 15, …

2. A short, independently reconstructed proof for the earlier R6+R6 graph. The base graph is the incidence graph of a 3-CNF built from a 7-variable gadget U(a), found by computer search. U(a) has ten clauses, each of the fourteen internal signed literals occurs exactly twice, and the outer literal a occurs twice. The formula is U(x) ∧ U(¬x), with 15 variables and 20 clauses. For partial assignments in which every unassigned variable has both literals in clauses with no true literal, count the assigned variables plus the clauses with no true literal. The gadget satisfies:
   - this count is ≥ 7 when a is true;
   - it is ≥ 8 otherwise.

   Each bound is checked over the 3⁷ partial assignments of the gadget. Independent dominating sets of the graph correspond exactly to such partial assignments: for an assigned variable choose its true literal vertex, and choose a clause vertex exactly when no literal of that clause is true. Every unassigned variable must have both of its literal vertices dominated by chosen clauses. If the outer variable x is assigned, exactly one gadget has its outer literal true and its companion does not, so the total cost is at least 7 + 8 + 1 = 16. If x is unassigned, neither outer literal is true, so the cost is at least 8 + 8 = 16. The matching of the 15 variable-pair edges is maximal because all remaining vertices are clause vertices, which form an independent set.

   The graph is non-isomorphic to the particular earlier 50-vertex graph studied by Afrasyab: its outer variable edge is a bridge separating the two gadgets, whereas Afrasyab's graph has no bridge. However, the graph here is isomorphic to Butz's R6+R6, with the 15 variable-pair matching also preserved. The [explicit isomorphism certificate](scripts/check_butz_priority.py) verifies the 50 vertices, 75 edges and all 15 matching edges using the [pinned 5 September data](https://github.com/andrewbutz22-cosmic/cubic-domination-counterexamples/blob/524630ff9e66e57e0236b6040d5aa9956500f86d/counterexamples.json); the source's higher-regularity section uses the same blow-up. Both were published earlier. The mathematical claims remain valid, but they are not new resolutions. Its proof never enumerates the 3¹⁵ assignments of the whole formula.

## Still open

- The earlier 11 December candidate report leaves degrees 4, 7, …, 34 and 5, 8, …, 26 (the two nonzero residue classes mod 3) outside its construction. This is the remaining range according to that report, not a proof of openness or independent verification of its claimed extensions.
- Δ = 4, 5, 6 for γ ≤ γₑ. The blow-ups say nothing about γ. For Δ = 6 the 100-vertex blow-up is within Gupta's verified range (γ ≤ γₑ up to 140 vertices).

The blow-up argument does not reach Δ = 4 from these cubic formula graphs: the lifted matching on variable pairs requires equal class sizes on the two literals of each variable. With positive integer class sizes and degree 4, every clause has one literal class of size 2 and two of size 1. The degree equation for a literal whose opposite class has size 2 forces both incident clause classes to have size 1. Thus every clause class has size 1, but then all literal class sizes must be 2, contradicting the clause degree equation. This excludes only that matching-lift construction, not other counterexamples in degree 4.

## Lean

`Txgraffiti3.main` proves, for every t ≥ 1, that `G t` is `3t`-regular, `saturationNumber (G t) ≤ 15t` and `16t ≤ indepDominationNumber (G t)`. `exists_regular_counterexample` restates this for every degree Δ with 3 ∣ Δ and Δ > 0. `not_statement` refutes the formal-conjectures statement. The definitions are copied verbatim from formal-conjectures. All three theorems use only the standard axioms.

| File | Contents |
|---|---|
| `defs.lean` | the formal-conjectures definitions and statement |
| `gadget.lean` | the gadget and its finite check (`decide +kernel`, about a minute) |
| `formula.lean` | the formula U(x) ∧ U(¬x) and the bound 16 for every valid partial assignment |
| `graph.lean` | the graphs `G t`: regularity, the maximal matching, independent dominating sets |
| `main.lean` | the main theorems |

## Scripts

```bash
cc -O2 -o check scripts/check.c && ./check
```

`check.c` builds the 50-vertex graph and computes μ* = 15, i = 16 and γ = 16 by exact branch and bound, in about two seconds. So this graph also refutes γ ≤ γₑ for Δ = 3, like the earlier one.

```bash
cc -O2 -o search_gadget scripts/search_gadget.c -lm && ./search_gadget 7 200000 2
```

`search_gadget.c` finds gadgets of this kind in seconds. The last argument seeds the C library's `rand`, so which seeds succeed depends on the platform: on macOS seeds 2, 4 and 7 find a gadget and seed 1 does not. If one seed finds nothing, try another.

```bash
cc -O2 -o regular_check scripts/regular_check.c
nauty-geng -cq -d4 -D4 14 | ./regular_check
```

`regular_check.c` reads graph6 lines and reports graphs with i > μ*. Run on all connected regular graphs, it found no counterexample for:

| Degree | Orders | Connected graphs checked (23 December 2026) |
|---|---|---:|
| 3 | n ≤ 20 | 556,471 |
| 4 | n ≤ 14 | 100,840 |
| 5 | n ≤ 14 | 3,467,295 |
| 6 | n ≤ 13 | 376,002 |

Total: 4,500,608 graphs, no positive gap. Generated with nauty 2.9.3; the two largest timeouts (degree 3/order 20 and degree 5/order 14) were completed using all eight disjoint `res/8` classes of `geng`, with generation and processing counts matching in every class. This is only a bounded absence of counterexamples.

These ranges are smaller than those in the research log above.

The independent [gadget and bridge check](scripts/check_audit.py) verifies both gadget bounds over all partial assignments and tests non-isomorphism to Afrasyab's particular graph. Run `python3 scripts/check_butz_priority.py` from the problem directory to verify the explicit isomorphism to Butz's prior R6+R6 graph and reject a mutated bijection.

OR-Tools CP-SAT independently gives i = 32 for the 6-regular blow-up (100 vertices) and i = 48 for the 9-regular one (150 vertices).
