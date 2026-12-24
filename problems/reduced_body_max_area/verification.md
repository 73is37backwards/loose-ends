# Verification

Review date: 24 December 2026.

## Gate 0 — candidate (pass)

The question is the extremal problem behind a 2005 conjecture on reduced bodies, the maximum-area counterpart of Pál's 1921 theorem. The answer is exact, applies to all planar reduced bodies and is not a special case.

## Gate 1 — source, scope and priority (pass, bounded search)

- Source: [Kominers, arXiv:2606.28612v1](https://arxiv.org/abs/2606.28612), 26 June 2026, Section 7: for the supremum $M$ of the areas of planar reduced bodies of thickness $1$, "The exact value of $M$, whether it is attained, and if so by what body, are open questions." The paper answers the first two questions; since $M$ is not attained, the third one is void. The definition of a reduced body is the same.
- Closest earlier results: Lassak (2005), the bound $\pi/4$ for reduced polygons; Kominers (2026), a reduced body of area $0.786215\ldots$. [Pan and Jin (2026)](https://arxiv.org/abs/2612.11865) prove that strictly convex reduced bodies of any dimension have constant width; they give no area bound, and in the plane this is the case without gaps, where the area is at most $\pi/4$. (Most of that paper was read; the last third only in summary.)
- Searches on 24 December 2026, at the choice of the problem and again for the final value: `2606.28612`, `Lassak`, `Kominers`, `reduced body/bodies`, `thickness`, `maximal/largest area`, `(π+√3)/6`. General web search, arXiv, OpenAlex and Zenodo; GitHub issues, pull requests and code in TrureTuring, Left to Solve, Formal Conjectures, OpenAI/math, LuminaBench, Cinna Davis, DannyExperiments, Open Math Results, Rethlas, AIM, VibeMath, Vibemathed, sniper and aftd; start or index pages of Palomar, ProofXiv, Hexagon, aiXiv, Is It Solved?, Clopen, Left to Solve, TrureTuring, Open Proof Network, Trough, House of Vibe, Evidence Press, Mathematics Distributed Systems, Orchard Math, AI Proof Watch and Math Release Atlas. No solution was found. The web, arXiv and Zenodo searches were repeated after the formalization, with the same outcome.
- Limits: Conjectures.io (HTTP 522) and UnsolvedMath (HTTP 429) were not available. Several registry pages load their entries dynamically, so a page without a match is weak evidence. MathOverflow, zbMATH, Google Scholar and Preprints.org were only covered through the general web search. This is not a guarantee of priority.

## Gate 2 — mathematics (pass)

An independent reviewer (an AI agent which did not develop the proof) reconstructed Sections 2–5, the supersolution lemma, the discretization argument, the near-region lemma and the case logic, and compared the programs with the text line by line. No mathematical error was found. The review found:

- four of the parameter rows for the far region gave bounds above the target, because of a bad multiplier $k$; they were replaced (and one tight row was improved) and rerun;
- missing explanations in Sections 6.2 and 6.3 (one window for each landing point, derivative bounds, the state before the second gap), now added;
- no overlap between the near and the far regions; the near box was enlarged to $s\le8.1^\circ$, $g_2\ge51.9^\circ$ and proved again;
- minor points of notation, and an exit code which did not signal failure. All were corrected.

The same reviewer then checked the corrected text, the final results and the table, and repeated the tightest case with $N=8000$ (the same bound, $0.103566$). There was no remaining mathematical objection; the last remarks were on wording and were applied.

The reviewer also tried to beat the bound by optimizing two to seven gaps, their signs and the density. The best value was $J=0.107359$, near the expected optimum, against $\varphi^*=0.107503$.

A second independent AI reviewer examined the formalization: the definitions and the final statement, forbidden constructions in all Lean files, the use of every certificate without extra hypotheses, a numerical test of the family in `Lower.lean` (minimal width $1$, area up to $0.812272$), and the agreement of Section 9 of the paper and of these pages with the Lean files. There was no objection to the mathematics or to the formal statement. The remarks on wording were applied. This reviewer did not run Lean and did not check the intermediate modules line by line; those proofs are checked by the kernel.

## Gate 3 — formal and computational evidence

**Lean: complete theorem.** `ReducedBody.reduced_body_max_area` in [main.lean](lean/main.lean) states that every planar reduced body has area less than $\frac{\pi+\sqrt3}6\Delta^2$, and that for every smaller constant there is a reduced body of thickness $1$ which exceeds it. The definitions of width, thickness and reduced body are in [Basic.lean](lean/Basic.lean); area is Lebesgue measure on the Euclidean plane. There are no hypotheses taken from the literature. The axioms are `propext`, `Classical.choice` and `Quot.sound`; the finite computations are done by the kernel (`decide +kernel`), not by compiled code.

| Files in `lean/` | Content |
| :--- | :--- |
| `Basic`, `Cut`, `Gap`, `Structure`, `Chords` | support functions, structure of the gaps, reflection |
| `Area`, `Polygon`, `AreaSum`, `Path` | area bound from finitely many directions |
| `Potential`, `Short`, `Reduction`, `Select` | the control problem and the choice of the largest gap |
| `Pack*`, `Expr`, `Tiles`, `Tree` | verified test for nonnegativity of polynomials on boxes |
| `PolyPot`, `Far`, `NearPot`, `Near` | certificates and their meaning |
| `Cert32`–`Cert98`, `CertNear` | generated data: 27 potentials, and the pair near the optimum |
| `Upper`, `Hull`, `Lower`, `Bridge`, `main` | upper bound, construction, and the final statement |

The coefficients in the certificates were found by linear programming in floating-point arithmetic; Lean checks the resulting inequalities exactly. The original 59-module organization was reported to compile sequentially on the development machine, but two independent GitHub CI attempts were cancelled and an independent local run exhausted memory in `CertNear`.

The certificate data and the original kernel-checked batches now live in `lean/certificates/`, with a dependency chain to serialize the expensive evaluations. The near-region eight-box check is decomposed into eight kernel-checked lemmas and recombined to prove the same `chk8` predicate. No polynomial, box, tile, hypothesis, conclusion or coverage requirement is removed. The main theorem and its mathematical dependencies are unchanged. Reproducible compilation and the headline axiom audit must pass on the final PR head before release.

**Programs outside Lean.** They were written before the formal proof, for the argument in Sections 6 and 7 of the paper, and are kept as an independent check.

Commands, from `scripts/`:

```sh
cc -O3 -march=native -ffp-contract=off -o /tmp/far_bound far_bound.c -lm
python3 run_far.py /tmp/far_bound 4     # about 40 minutes on 4 cores; writes far_results.txt
python3 run_far.py --check              # only checks the recorded results and the coverage
c++ -std=c++17 -O2 -ffp-contract=off -o /tmp/local_bound local_bound.cpp && /tmp/local_bound
python3 check_construction.py
DUMP=/tmp/v.bin /tmp/far_bound 2000 .08 49.5 50 .4 0 0; python3 check_supersolution.py /tmp/v.bin
python3 check_supersolution.py /tmp/v.bin bad   # negative control
```

| Check | Outcome |
| :--- | :--- |
| Far region, 71 + 27 cases | all bounds below $0.1036$ (target $0.107503$); coverage check `PASS`; a raised bound or a deleted interval gives `FAIL` |
| Near region (interval arithmetic) | `cube: 1 1`, `outside cube: PROVED`, 11,575 boxes, no failures |
| Construction, area and width from boundary points | areas $0.80052$ to $0.81225$, width $1$; the control $g=61^\circ$ violates $\lvert\rho\rvert\le1$ |
| Random test of the computed function (about 24 million points) | no violation; a lowered function is rejected |

The run of `far_bound` with $N=2000$ in the last test prints `FAIL`: this mesh is too coarse for the bound, but the inequalities which are tested hold for every mesh.

Limits: `check_supersolution.py` tests only the function $V_2$ (case (a) and the last state of case (b)), not $V_0$ and $V_1$; the reviewer tested their transitions once, on a coarse mesh, without finding a violation. `far_bound.c` uses double precision with an allowance of $10^{-12}$ per step, not interval arithmetic. `local_bound.cpp` assumes that the C library's trigonometric functions have an error below 1.8 units in the last place. The programs were run on one machine (Apple silicon, clang).

## Gate 4 — presentation (pass)

The paper was compiled with Tectonic (which repeats the run until the references are stable) without warnings about references or overfull boxes. All pages were inspected as rendered. Author, year, volume and pages of the references by Lassak and by Lassak and Martini were compared with Crossref; the quotation and the definition were compared with the text of the arXiv paper.

## Gate 5 — release

The CI of the pull request must pass on its final head. Merging is the maintainer's decision.
