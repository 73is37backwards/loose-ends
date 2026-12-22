# Verification

## Statement and source fidelity

- V. F. Lev, *Simultaneous approximations and covering by arithmetic progressions in F_p*, J. Combin. Theory Ser. A 92 (2000), 103–118, [DOI](https://doi.org/10.1006/jcta.1999.3034). The [author's DVI preprint](https://math.haifa.ac.il/seva/Papers/simcov.dvi) was recovered and read directly. Conjecture 1 (preprint p. 3) gives the displayed asymptotic as primes tend to infinity for each fixed $n\ge3$; Theorem 1 on that page gives the upper bound when $p>6^{n-1}/n$; Theorem 3 establishes the case $n=3$. The article defines length as cardinality minus one (span), and states $\ell_2=1$.
- E. Croot and V. F. Lev, *Open problems in additive combinatorics*, CRM Proc. Lecture Notes 43 (2007), 207–233, [Problem 7.8, preprint p. 24](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=24), restates this exact conjecture. The present theorem is pointwise in fixed $n$, not uniform in $n$.
- L. Clozel, H. Oh and E. Ullmo, *Hecke operators and equidistribution of Hecke points*, Invent. Math. 144 (2001), 327–351, [DOI](https://doi.org/10.1007/s002220100126), [Corollary 1.8(1), author PDF p. 7](https://ullmo.ihes.fr/publications/COU-Invent.pdf#page=7). This is the qualitative equidistribution statement for the precise invariant-factor type. Its quantitative part (2) is not used for all dimensions.
- O. Simhi, [arXiv:2409.14375v1](https://arxiv.org/abs/2409.14375v1), equations (2.5)–(2.6) on p. 6 and Theorem 5 on p. 7, explicitly formulate the average over normalized sublattices with quotient $(\mathbb Z/N\mathbb Z)^j$, for $1\le j\le d-1$ and fixed $d\ge2$, as $N\to\infty$. The proof uses $j=d-1$, $N=p$. Equidistribution supplies a suitable lattice for every sufficiently large prime, not just a subsequence; a small open basis neighborhood has positive invariant measure. Row and column conventions are related by transposition.

## Mathematical proof and formal scope

The paper proves the conjecture by the external Hecke equidistribution theorem and a sharp critical lattice construction. Its independent upper proof uses the classical Minkowski convex body theorem and the volume of the range norm unit ball. The exact Lev upper bound is already a published theorem and is used directly in the Lean formulation.

The central Lean premises `HeckeApprox` and `LevUpper` are theorem arguments, not custom axioms. The former is the explicit basis-form consequence of the cited equidistribution, obtained by applying it to an open neighborhood of a basis and asserting that the lattice quotient is additively isomorphic to $(\mathbb Z/p\mathbb Z)^{d-1}$. It assumes neither an AP result nor distinctness of the coordinates. The latter is the existing upper bound from Lev's Theorem 1 in the paper's exact span convention.

All new algebraic deductions are verified: the quotient-type bridge establishes the exact modulo image cardinal and containment of $p\mathbb Z^d$; the image generator construction proves distinct nonzero coordinates; the AP-index lift handles wraparound and the nonzero scalar; the stability lemma proves the lower estimate for all nonzero integer vectors; the assembly quantifies over all finite subsets of the required size and obtains the two-sided relative-error limit for every sufficiently large prime. The real scale is identified with the target expression. The original upper bound and the analytic Hecke theorem are not re-proved in Lean. The human proof also recalls the Minkowski upper argument as an alternative to invoking Lev's theorem.

The independent mathematical audit checked the exact statement, quotient type (not merely the index), range norm, zero-scalar issue, basis perturbation, and dimension/prime limits. No mathematical discrepancy was found.

## Reproduction and tests

Run the repository's pinned Lean 4.36/Mathlib v4.36.0 build and axiom audit, and:

```sh
python problems/lev_ap_covering/scripts/check.py
```

The independent script checks:

- 278,076 fixed-dilation cases comparing the minimal circular-window span with the minimum range of integer lifts;
- 97,648 nonzero integer vectors in the proposed critical lattice;
- 3,500 exact rational perturbations of its basis;
- rejection of the mutant omitting the adjoined zero coordinate.

All passed. A separate independent reviewer also tested 1,252 translated sets over primes 3–13, 19,520 critical lattice vectors, and 3,000 rational perturbations with no failure. Numerical tests supplement the universal proof.

## Priority screen

Search performed on 22 December 2026 using exact title, DOI, author, Conjecture 1, Croot–Lev Problem 7.8, affine diameter, shortest covering progression, simultaneous approximation, lattice minima and Hecke equidistribution terminology. The original paper, subsequent survey and exact external theorem statements were inspected. No matching resolution for fixed $n\ge4$ was located. R. Kadlec's November 2026 preprint [Hexagon 2611.01310v2](https://hexagonmath.org/2611.01310v2) concerns three residues and composite moduli; it is a separate problem.

Global all-state GitHub PR queries for the DOI and the authors with Problem 7.8 returned no matches; broad title/affine-diameter searches returned unrelated results. Fork-inclusive repository queries for the exact title/affine diameter/Lev with progression covering returned none. Public registry checks: ProofXiv direct paper queries for `affine diameter`, `covering by arithmetic progressions`, and `Lev` returned HTTP 200 and zero matches. The full Left to Solve `/api/solved` response (HTTP 200, 31,096,391 bytes) contained no exact title, DOI, affine-diameter or Problem 7.8 match. A direct Palomar query returned no indexed hit; the dynamic registry search was not independently verified. Scoped searches for trureturing and other public archives found no matching resolution. This is a bounded priority screen, not proof of absence of every private or unindexed result.

## Final build

The exact development compiled locally with `-DwarningAsError=true`, Lean 4.36 and Mathlib v4.36.0. The mathematical and formal verification independently passed. Main declarations `LevCover.worstSpan_two`, `LevCover.scale_formula`, `LevCover.basis_lower`, and `LevCover.asymptotic` each depend only on `propext`, `Classical.choice`, and `Quot.sound`. The two external published results remain explicit local hypotheses of the asymptotic theorem; there is no new axiom. The proof of the quotient and modular bridges likewise has only the three standard axioms.

Final repository-qualified modules (all four) compiled with `-DwarningAsError=true`, exit 0. The axiom audit on the exact release reported precisely `[propext, Classical.choice, Quot.sound]` for all nine declarations:
- `LevCover.crit_pair`
- `LevCover.stability`
- `LevCover.quotient_type_bridge`
- `LevCover.image_generator`
- `LevCover.ap_lift`
- `LevCover.worstSpan_two`
- `LevCover.scale_formula`
- `LevCover.basis_lower`
- `LevCover.asymptotic`

The three-page PDF compiled from the exact included source using Tectonic 0.17.0, with no warnings. All pages were rendered and visually inspected. SHA-256:
- `paper.tex`: `13eba25a85565656b1604e14f77abbb98784240b163a1573f87e1d29189f20fa`
- `paper.pdf`: `0ed7fc787c167a4fcd5ddcb1a67b9590d04fb2717a4c0c5dd44268e3c23137a1`

The two hash values were checked against the exact release copies. No compiled Lean artifacts or draft sources are included.
