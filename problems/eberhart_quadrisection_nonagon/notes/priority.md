# Source and priority record — Eberhart's convex odd-gon quadrisection bound

## Exact original problem and scope

Read Carl Eberhart, [*Revisiting the quadrisection problem of Jacob Bernoulli*](https://arxiv.org/abs/1611.06658), arXiv:1611.06658v1 (21 November 2016), §6, p.7, Conjecture 1, published in *Forum Geometricorum* 18 (2018), 7–16. It asserts an upper bound of $2n+1$ quadrisections for any convex $2n+1$-gon, and separately predicts equality for polygons sufficiently close to regular. The first is disproved here (strengthening an earlier refutation by Seamons based on at least seven distinct quadrisections to infinitely many quadrisections); the second is not addressed. The source defines quadrisections by perpendicular segments making four equal areas, not concurrent cevians.

The author's [*A model for the space of convex quadrilaterals*](https://arxiv.org/abs/2609.26961), arXiv:2609.26961v1 (22 September 2026), §5, p.10, explicitly restates the odd-gon bound for polygons with $2n+1$ vertices. It states his attempts had failed to prove or disprove it, explains possible quadrisections as pairs of perpendicular bisecting lines parameterized modulo a quarter turn, and recognizes a square's infinitely many quadrisections. This corroborates the exact counting convention (unordered unoriented pairs), with no genericity or isolation hypothesis in the odd-gon conjecture. The earlier author draft at [sagelets.cocalc.com/images/space_of_quads.pdf](https://sagelets.cocalc.com/images/space_of_quads.pdf) contains the same discussion.

MathDB [entry 334649](https://mathdb.com/p/334649/quadrisection-bound-for-convex-odd-gons) describes three concurrent cevians; that description is inconsistent with the original and is not the definition used here. Oleg R. Musin, [*The Bernoulli problem for orthogonal partitions of a simplex*](https://arxiv.org/abs/2611.39014), v2 (15 December 2026), §1.1 and later results, explicitly counts unordered pairs of unoriented perpendicular lines of triangles and develops higher-dimensional simplex partition results. The triangle theorem and generic nondegeneracy statements for simplices do not decide the bound for arbitrary convex odd-gons. No matching refutation was found in that paper.

## Mathematical checks

The explicit compact convex polygon is the intersection of seven common square/diagonal half-planes and two further half-planes. Exact vertical slices show its equality with the convex hull of nine listed integer points; the sum of neighboring supporting normals uniquely exposes each, proving exact extreme-point count (no dummy collinear vertices). A neighborhood of the origin lies inside.

The symmetry of the reference octagon under $(x,y)\mapsto(-y,x)$ yields equal quadrant areas. Its total area is 504. The old and replacement cut areas are both 18. The two cuts lie in $[3,12]^2$; for every slope in $(-1/4,1/4)$ both cuts lie strictly in the same sector. All separating lines have Lebesgue measure zero and all four closed sectors jointly cover the polygon. Equal areas therefore are exactly 126. The zero lines of the two perpendicular normal coordinates cross in the interior, and the unordered pair is injective on the real slope interval; the off-by-quarter-turn identification would require $st=-1$, excluded by $|st|<1/16$.

The independent exact rational verifier checked half-plane/vertex geometry, exposure, cut area, polygon area, 553 rational slopes with exact four-sector areas, and negative controls. This is supplementary testing; the continuum theorem is proved independently of finite sampling.

## Lean

Five modules, compiled on the repository's pinned Lean 4.36.0/mathlib toolchain with warnings as errors and default elaborator limits; the independent audit found 164 owned declarations with only standard axioms `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, `admit`, `native_decide`, or additional axioms. No unformalized mathematical premise remains in the counterexample.

| Module | Key statements |
|---|---|
| `lean/CornerCuts.lean` | Actual equal cap areas 18, cut confinement and measurability |
| `lean/Nonagon.lean` | `vertices_card`, `nonagon_eq_hull`, `extreme_points_nonagon`, exposed vertices, convexity, interior |
| `lean/Crosses.lean` | Quarter-turn measure preserving, `four_equal_areas`, null lines, `cross_injOn` |
| `lean/Area.lean` | `sum_four_areas`, `nonagon_area`, `each_area_126` |
| `lean/main.lean` | Actual `IsQuadrisection`, `cross_is_quadrisection`, `continuum_quadrisections`, `eberhart_counterexample` |

The literal headline asserts existence of a finite vertex set of cardinality 9 whose convex hull is compact and convex with nonempty interior, extreme points exactly that set, and infinitely many true geometric quadrisections. Its geometric definition uses nonzero orthogonal Euclidean normals and actual product Lebesgue measure of four sectors, with each area equal to one fourth of total. The product coordinates are the real planar coordinates (dot products are explicit Euclidean dot products). The interval theorem additionally proves distinct unordered line pairs indexed injectively by an open real interval.

Committed Lean source SHA-256 hashes (matching `SHA256SUMS`):

- `lean/CornerCuts.lean`: `d0ea91577ff3ab4d2f473651c74848e1888a34d39df87441af79f4e205fde32c`
- `lean/Nonagon.lean`: `8a528f47638fb6a5f9e92c5127c682887d9dd272edc3966050e376f4667f0bf9`
- `lean/Crosses.lean`: `29e5fbeffa2766e6301610217d792f79ac1144be3f494847d44e11d535e613ed`
- `lean/Area.lean`: `0e8218b0494c4dd44ebff6b7fbd6b26131c3184d39294f468f22f7bd44a899d3`
- `lean/main.lean`: `9bdae1038d7925691e2edf4d157d251542442ff153b34a0a029359de3832d440`

## Priority audit — 25 December 2026

### Prior Zenodo refutation of the $2n+1$ upper bound

- **John Seamons**, [*Two Exact Witnesses for Perpendicular Quadrisection*](https://doi.org/10.5281/zenodo.23462455), Zenodo (version 1, **20 October 2026**), DOI `10.5281/zenodo.23462455` (concept DOI `10.5281/zenodo.23462454`).
- **Scope and chronological priority**: Seamons exhibits a strictly convex integer pentagon with vertices $(0,-20), (14,0), (12,9), (-12,9), (-14,0)$ (area $514$) admitting at least $7$ perpendicular quadrisections, exceeding Eberhart's conjectured bound $2n+1=5$ for pentagons. This is a prior explicit refutation of the same $2n+1$ upper-bound clause of Eberhart’s Conjecture 1. The Zenodo record was created 2026-10-19 01:59:39.350534 UTC and lists publication on 20 October 2026. We make no claim of absolute first priority.
- **Distinct contribution of this entry**: Our construction is an independent, elementary, Lean 4-formalized integer nonagon admitting a **continuum (open real interval / infinitely many)** of distinct perpendicular quadrisections, refuting **finiteness itself** for convex odd-gons (Seamons’s Theorem 1 establishes **at least** seven and explicitly does not claim the exact count; Eberhart’s September 2026 §5 remark notes infinitely many quadrisections for the square). The public Seamons PDF was obtained and read; its proof uses four exact sign certificates, continuity and reflection, not a continuum construction.

### Broader literature and search coverage

Search aliases: Eberhart; Bernoulli quadrisection; exact original title; arXiv:1611.06658, 1611.06658v1, 2609.26961, 2609.26961v1; Forum Geometricorum 18 (2018) 7–16 and FG201802; quadrisection, quadrisect, perpendicular equal-area partition, convex odd-gon, convex polygon, nonagon, infinitely many quadrisections; exact conjecture clause and equivalent unoriented perpendicular-line formulation. Initial and follow-up checks used academic web indexing, arXiv, Zenodo, Crossref, author pages, MathOverflow and StackExchange searches, problem registries and direct GitHub checks. The published journal PDF link was unavailable in direct access, but the complete original arXiv text and the updated author's arXiv text were obtained and inspected. zbMATH Open returned 403; Preprints.org returned a verification page. Apart from Seamons’s October 2026 pentagon refutation based on at least seven distinct cuts, no earlier counterexample—and in particular no prior construction exhibiting infinitely many perpendicular quadrisections for a convex odd-gon—was identified. Absolute priority is not asserted.

### Direct solution-store checks

Revision-specific public HEAD trees, repository catalogues/source indexes, code-text search, and issue/PR searches checked. All branch-name listings were searched against exact aliases (matching none), including 20,843 public TrureTuring branches and 973 Left to Solve branches. Branch-name search is not exhaustive content search over all branches, and a negative index is not proof of absence.

| Store | inspected public revision | evidence |
|---|---|---|
| TrureTuring | 0ff0a4597a22fe55afe4a3ee9f9178e364f824ce | recursive root truncated, but complete Problems (3,224), Blueprint (52,553), Library (4,744), Golden (25,083) and Reg (10,175) subtree path indexes checked; none matching exact names; README, public mdbook open-problem index and trureturing.org catalogue texts checked; GitHub connector repository code search for quadrisection, author and source IDs checked; issues/PRs searched. |
| Left to Solve | ae3d5f1ddc0cddc17f1b335b58e2f9faab62765f | recursive root truncated (63,913 paths), README and hosted solved catalogue checked, code text and issue/PR search by exact aliases no target; retry direct data/statements/proofs subtree blocked by public API rate limit. |
| Google DeepMind Formal Conjectures | 5f2098d5aa4410777edbbc2d49b5b8671eec7835 | 3,153 paths complete; README, PROOFS, STATEMENTS and connector code text checked. |
| OpenAI mathematics | 25d68c071b4859f800ddbe07a3d51f37830104d2 | 54,906 paths truncated, README, CONTENTS, history and overview TeX checked; connector code search returned *Quadrisection.lean* and *DyadicRefinement.lean* in transcendence/period bounds/surface energy/metric mesh, referring to unrelated triangle-mesh refinement. |
| LuminaBench | 3095af08cf2189d8e494784f08906d47693f7c7d | 1,747 paths complete, README and connector code text checked. |
| Cinna Davis | 92b4b102a35aa856a90b21b7973a3946155f320c | 19,878 paths complete, README, CONTENTS, HISTORY and public dated catalogue. |
| DannyExperiments | 9e3869c6edb59193503e002c297e24eb8b996a2c | 14 paths complete, README checked. |
| Open Math Results | c1303db6910f8cc8466705e245bf61ea0d2ee43f | 10,775 paths complete, README and connector code text checked. |
| Rethlas results | 895e3d12ba02224c9d8ba8d52882184c77afc8af | 35 paths complete, manuscript index checked. |
| AIM | 29860350ae22fb3bd104cc0ba0c1051a9219b537 | 5,752 paths complete, README/catalogue checked. |
| VibeMath | b97b11de6be385c3c7b10aeca8863bf244b96611 | 841 paths complete, English and Chinese README checked. |
| Vibemathed | 7e8399d1ca90697dd1740bf39575a481707303fc | 517 paths complete, README checked. |
| awesome-ai-math | e8a85881cc7242b848a4159c3e254dfbf18e8979 | 19 paths complete, README checked. |

An aggregate authenticated GitHub connector source-text query across the ten main solution stores returned zero exact Eberhart or both arXiv identifier hits, and only the two unrelated OpenAI mesh hits for quadrisection. Public GitHub issue/PR searches across all statuses found zero Eberhart/quadrisection, exact source IDs, odd-gon/quadrisection, or nonagon/quadrisection matches; general quadrisection matches concerned unrelated OEIS, mesh or software. The public GitHub API core rate limit was reached during additional subtree retrieval and some individual connector queries were rate limited; indexed source searches and direct initial trees provide alternatives, but not exhaustive coverage.

### Registries and publication indexes

Direct Zenodo search identified John Seamons, [*Two Exact Witnesses for Perpendicular Quadrisection*](https://doi.org/10.5281/zenodo.23462455) (version 1, 20 October 2026; concept DOI `10.5281/zenodo.23462454`), documented above. Direct accessible listing text for TrureTuring's two catalogues, Left to Solve solved results, Cinna Davis history, Palomar Registry, ProofXiv, aiXiv, Is It Solved?, Clopen Solutions, Open Proof Network (all problems), Trough, House of Vibe Research, Evidence Press releases, Mathematics Distributed Systems, Orchard Math, AI Proof Watch, Math Release Atlas, Hexagon, and Erdős Problems did not show a matching exact author, source ID, or quadrisection problem. Some catalogues are dynamic or partial; Conjectures.io returned HTTP 522 and UnsolvedMath returned HTTP 429. These limitations are disclosed, not treated as positive evidence of novelty.

## Initial manuscript (historical verification)

Tectonic compilation (`tectonic --reruns 2 paper.tex`) of the final two-page TeX completed with zero warnings or errors. Both pages were rendered and visually inspected. The figure is a vector schematic of the integer polygons and one of the perpendicular crosses, with both caps labelled 18. Final hashes (matching `SHA256SUMS`):

- `paper.tex`: `ece6b3d56f53bbaa9472010b3b0d641f5bec4e07f1caeb621bb176cc63b7704f`
- `paper.pdf`: `b41a302dfa15e5fb16e57fe0dfbc12b9abb498a1b4c1e5d3d4aecabd5d5f733c`

Independent review of the construction, definitions, exact formalization, and final PDF is recorded separately in the review accompanying the commit. This is AI-developed research; there is no assertion of human authorship, peer review, or absolute priority.


## Expanded priority audit — 25 December 2026 (late UTC)

Further global GitHub PR/issue/code searches by Eberhart, both source identifiers, exact title, nonagon, odd polygon, quadrisections, and the earlier solution repositories (including the full Kiwi catalog and both truth-mines trees) found no matching continuum theorem. Public bibliographic searches in OpenAlex, DataCite, Zenodo and scholarly web indexing located the exact earlier pentagon refutation above and the related [John Seamons, *Counterexamples to the Pentagonal Pizza Conjectures*](https://doi.org/10.5281/zenodo.23462615), Zenodo 20 October 2026 (record created 2026-10-19 01:58:28.262229 UTC). Its PDF was downloaded: Theorem 1 produces a strictly convex pentagon with **two** distinct perpendicular equal-area pairs through one point (unequal alternating angles), disproving the uniqueness conjecture of [Berele–Catoiu (2022)](https://doi.org/10.1080/00029890.2022.2038005); Theorem 2 concerns perimeter. Its corner-trimming construction adjusts areas for specified pairs, but neither proves a continuum nor states the nonagon conclusion. The earlier [Berele–Catoiu, *Bisecting envelopes of convex polygons* (2022)](https://doi.org/10.1016/j.aam.2022.102342), Proposition 2.4, characterizes points through which infinitely many *area-bisecting individual lines* pass, not perpendicular pairs dividing the region into four equal parts. A supplementary public MathOverflow/Math StackExchange API query for quadrisection, Eberhart, equal-area perpendicular cuts and odd/nonagon aliases found 19 distinct questions, including [MSE 567440](https://math.stackexchange.com/questions/567440) (no answers) and [MSE 838257](https://math.stackexchange.com/questions/838257) (ordinary existence by continuity in the direction). None contained the stronger continuum assertion. These searches are bounded and do not establish absolute priority.
