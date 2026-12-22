# Verification

## Statement and source fidelity

- M. Bras-Amorós, *The ordinarization transform of a numerical semigroup and semigroups with a large number of intervals*, J. Pure Appl. Algebra 216 (2012), 2507–2518, [DOI](https://doi.org/10.1016/j.jpaa.2012.03.011), [arXiv:1203.5000](https://arxiv.org/abs/1203.5000), introduces the sequence in the high-ordinarization context (preprint p. 11). The sequence is not attributed to the later paper.
- M. Bernardini and F. Torres, *Counting numerical semigroups by genus and even gaps*, Discrete Math. 340 (2017), 2853–2863, [DOI](https://doi.org/10.1016/j.disc.2017.08.001). The conjecture is (C) in [v1, §5 p. 13](https://arxiv.org/pdf/1612.01212v1#page=13), first posted 5 December 2016, and (D) in [v2, §5 p. 14](https://arxiv.org/pdf/1612.01212v2#page=14), revised 13 August 2017. Both give $f_g\sim\varphi^{2g}$. Theorem 4.4 identifies the original closed-set count with the population of genus-$3g$ semigroups having precisely $g$ even gaps. Proposition 5.1 discusses asymptotic proportionality; the proved divergent ratio refutes this interpretation as well as a limiting ratio of one. Corollary 4.16 only provides the earlier, weaker bounds.
- The [2018 GASCom presentation](https://gascom2018.hua.gr/wp-content/uploads/2018/08/Tuesday_9_Different_Bras_Amoros.pdf#page=113) restates (D) as a conjecture. [Quasi-Ordinarization Transform of a Numerical Semigroup (2021)](https://doi.org/10.3390/sym13061084) supplies further initial terms, not the new exponential lower bound. [OEIS A210581](https://oeis.org/A210581) records the first sixteen terms and both originating articles; there is no corresponding formula in the entry.
- Scope: this refutes the proposed asymptotic through an exponential lower bound with strictly larger base valid for every genus. It does not determine the exact exponential growth or resolve monotonicity of the entire sequence.

## Mathematical and formal proof checks

All five repository-qualified Lean modules compile against Lean 4.36 and Mathlib v4.36.0 using `-DwarningAsError=true`. No placeholder, new axiom, unsafe declaration or native computation is used.

`EvenGapGrowth.population_iff` proves that membership in the finite population is equivalent to the literal gapset conditions (closure of its complement, cardinality $3g$, and $g$ even gaps). The standard Frobenius bound needed to exhaust the population is proved internally. `Words` and `Marks` encode the two-coloured compositions; `Construction` verifies closure, parity and exact counts, including genus zero; `Counting` proves the injection by recovering all choices from the gaps; `Main` proves the real exponential estimates and divergence.

The only fact imported mathematically from the source article is the published identification of that population with the original notation $f_g$ (Theorem 4.4), explicitly cited in the paper. No Lean theorem assumes this conjecture or its conclusion, and there is no custom axiom.

Audit output for the final declarations:

```
EvenGapGrowth.population_iff   [propext, Classical.choice, Quot.sound]
EvenGapGrowth.lower_bound      [propext, Classical.choice, Quot.sound]
EvenGapGrowth.lower_step       [propext, Classical.choice, Quot.sound]
EvenGapGrowth.count_sharp_rate [propext, Classical.choice, Quot.sound]
EvenGapGrowth.count_rate       [propext, Classical.choice, Quot.sound]
EvenGapGrowth.divergence       [propext, Classical.choice, Quot.sound]
```

The independent review of the mathematical proof, source statement and all five Lean modules found no discrepancy. An independent enumerator also checked 3,861 constructed semigroups through genus parameter 8 without a closure, cardinality or duplicate failure. The Python script included here supplies a separate reproducible check.

## Reproduction

From the repository root, build the Lean modules with the pinned project toolchain (e.g. `lake build` and the repository axiom audit). Run:

```sh
python problems/bras_amoros_even_gap_growth/scripts/check_counts.py
```

Expected sequence table, for $0\le g\le9$:

```
g   number of T    f_g    L_g
0        1           1       1
1        1           2       2
2        2           7       6
3        4          23      16
4        7          68      44
5       12         200     120
6       23         615     328
7       39        1764     896
8       67        5060    2448
9      118       14626    6688
```

The check uses numerical-semigroup trees and all compatible subsets of each gapset, then independently generates every member of the new lower-bound construction and verifies closure, genus, parity count and distinctness. It separately counts the literal genus-$3g$ population for $0\le g\le6$ via the semigroup tree, and rejects an incorrect odd-onset mutant. These finite checks supplement the universal Lean proof.

The two-page PDF was compiled from the exact included LaTeX source with Tectonic 0.17.0, no warnings. Both pages were rendered and visually inspected. The paper has no author credit assignment.

## Priority screen

Search performed on 22 December 2026 using the exact article title, authors, arXiv identifier, sequence A210581, equivalent closed-set and even-gap descriptions, growth rate, conjectured golden ratio and refutation terminology. Results from arXiv, OEIS and publisher records were compared with the primary statement. Searches of public web indexes scoped to ProofXiv, Left to Solve, Palomar, and the trureturing library found no matching refutation. Global GitHub all-state PR searches for `A210581`, `1612.01212` and the two authors with `semigroup` returned no results; exact issue searches returned none. Fork-inclusive repository searches for `A210581` and `semigroup-closed` returned no relevant repository. A broader search identified other different semigroup questions. This is a bounded, documented priority check, not an assurance against every unpublished or unindexed result.

Direct registry checks succeeded (HTTP 200): ProofXiv paper searches `semigroup` and `A210581` each reported zero matching papers; the Left to Solve complete `/api/solved` response contained no A210581, Bernardini–Torres, even-gaps or semigroup-closed match. The direct Palomar query yielded no indexed matching text; its full dynamic search was not independently verified.

Final SHA-256:
- `paper.tex`: `ad3892147411913b7658b0991a5da27fce0ed041144e485bbf2abaf3b86d5501`
- `paper.pdf`: `4af26917b7cf65851400bdc2af48118271efef79430e2acde0146568f34472b1`
