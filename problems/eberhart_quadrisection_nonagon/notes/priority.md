# Source and priority record — Eberhart's convex odd-gon quadrisection bound

## Exact original problem and scope

Read Carl Eberhart, [*Revisiting the quadrisection problem of Jacob Bernoulli*](https://arxiv.org/abs/1611.06658), arXiv:1611.06658v1 (21 November 2016), §6, p.7, Conjecture 1, published in *Forum Geometricorum* 18 (2018), 7–16. It asserts an upper bound of $2n+1$ quadrisections for any convex $$2n+1$$-gon, and separately predicts equality for polygons sufficiently close to regular. The first is disproved here; the second is not addressed. The source defines quadrisections by perpendicular segments making four equal areas, not concurrent cevians.

The author's [*A model for the space of convex quadrilaterals*](https://arxiv.org/abs/2609.26961), arXiv:2609.26961v1 (22 September 2026), §5, p.10, explicitly restates the odd-gon bound for polygons with $2n+1$ vertices. It states his attempts had failed to prove or disprove it, explains possible quadrisections as pairs of perpendicular bisecting lines parameterized modulo a quarter turn, and recognizes a square's infinitely many quadrisections. This corroborates the exact counting convention (unordered unoriented pairs), with no genericity or isolation hypothesis in the odd-gon conjecture. The earlier author draft at [sagelets.cocalc.com/images/space_of_quads.pdf](https://sagelets.cocalc.com/images/space_of_quads.pdf) contains the same discussion.

MathDB [entry 334649](https://mathdb.com/p/334649/quadrisection-bound-for-convex-odd-gons) describes three concurrent cevians; that description is inconsistent with the original and is not the definition used here. Oleg R. Musin, [*The Bernoulli problem for orthogonal partitions of a simplex*](https://arxiv.org/abs/2611.39014), v2 (15 December 2026), §1.1 and later results, explicitly counts unordered pairs of unoriented perpendicular lines of triangles and develops higher-dimensional simplex partition results. The triangle theorem and generic nondegeneracy statements for simplices do not decide the bound for arbitrary convex odd-gons. No matching refutation was found in that paper.

## Mathematical checks

The explicit compact convex polygon is the intersection of seven common square/diagonal half-planes and two further half-planes. Exact vertical slices show its equality with the convex hull of nine listed rational points; the sum of neighboring supporting normals uniquely exposes each, proving exact extreme-point count (no dummy collinear vertices). A neighborhood of the origin lies inside.

The symmetry of the reference octagon under $(x,y)\mapsto(-y,x)$ yields equal quadrant areas. Its total area is 504. The old and replacement cut areas are both 18. The two cuts lie in $[3,12]^2$; for every slope in $(-1/4,1/4)$ both cuts lie strictly in the same sector. All separating lines have Lebesgue measure zero and all four closed sectors jointly cover the polygon. Equal areas therefore are exactly 126. The zero lines of the two perpendicular normal coordinates cross in the interior, and the unordered pair is injective on the real slope interval; the off-by-quarter-turn identification would require $st=-1$, excluded by $|st|<1/16$.

The independent exact rational verifier checked half-plane/vertex geometry, exposure, cut area, polygon area, 553 rational slopes with exact four-sector areas, and negative controls. This is supplementary testing; the continuum theorem is proved independently of finite sampling.

## Lean

Five modules, compiled on the repository's pinned Lean 4.36.0/mathlib toolchain with warnings as errors; the independent audit found 164 owned declarations with only standard axioms `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, `admit`, `native_decide`, or additional axioms. No unformalized mathematical premise remains in the counterexample.

| Module | Key statements |
|---|---|
| CornerCuts | Actual equal cap areas 18, cut confinement and measurability |
| Nonagon | `vertices_card`, `nonagon_eq_hull`, `extreme_points_nonagon`, exposed vertices, convexity, interior |
| Crosses | Quarter-turn measure preserving, `four_equal_areas`, null lines, `cross_injOn` |
| Area | `sum_four_areas`, `nonagon_area`, `each_area_126` |
| Counterexample | Actual `IsQuadrisection`, `cross_is_quadrisection`, `continuum_quadrisections`, `eberhart_counterexample` |

The literal headline asserts existence of a finite vertex set of cardinality 9 whose convex hull is compact and convex with nonempty interior, extreme points exactly that set, and infinitely many true geometric quadrisections. Its geometric definition uses nonzero orthogonal Euclidean normals and actual product Lebesgue measure of four sectors, with each area equal to one fourth of total. The product coordinates are the real planar coordinates (dot products are explicit Euclidean dot products). The interval theorem additionally proves distinct unordered line pairs indexed injectively by an open real interval.

Source SHA-256 (private warning-as-error build; public import-layout changes may alter these file hashes):

- CornerCuts.lean: 63e125ee01a999d4d1947cbcb45e067e0e0d285e934a6df50702f9314e6e08ef
- Nonagon.lean: c5907e6fa2a32416288ed017601720a577a414eab6fda0a53ed7fb14381d665a
- Crosses.lean: 652ce9625602692436ed7e2d78a1df1b8c251e473ae37081dbc4f7d01c8c56f4
- Area.lean: ff03ee5aaad133949c7c3694e8a7a78e0c3345b3d14524b70cc4901540fecf0f
- Counterexample.lean: 05429ce6db6ddd596453e2147b7150e1a1b1ec513df4432bdf47c3e7b0d6dfff

## Priority audit — 25 December 2026

Search aliases: Eberhart; Bernoulli quadrisection; exact original title; arXiv:1611.06658, 1611.06658v1, 2609.26961, 2609.26961v1; Forum Geometricorum 18 (2018) 7–16 and FG201802; quadrisection, quadrisect, perpendicular equal-area partition, convex odd-gon, convex polygon, nonagon, infinitely many quadrisections; exact conjecture clause and equivalent unoriented perpendicular-line formulation. Initial and final checks used academic web indexing, arXiv, Crossref, author pages, MathOverflow and StackExchange searches, problem registries and direct GitHub checks. The author's September 2026 statement that the conjecture was undecided is particularly strong recent primary-source evidence. The published journal PDF link was unavailable in direct access, but the complete original arXiv text and the updated author's arXiv text were obtained and inspected. zbMATH Open returned 403; Preprints.org returned a verification page. No earlier matching counterexample was identified. Absolute priority is not asserted.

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

Direct accessible listing text for TrureTuring's two catalogues, Left to Solve solved results, Cinna Davis history, Palomar Registry, ProofXiv, aiXiv, Is It Solved?, Clopen Solutions, Open Proof Network (all problems), Trough, House of Vibe Research, Evidence Press releases, Mathematics Distributed Systems, Orchard Math, AI Proof Watch, Math Release Atlas, Hexagon, Erdős Problems and Zenodo did not show a matching exact author, source ID or quadrisection problem. Some catalogues are dynamic or partial; Conjectures.io returned HTTP 522 and UnsolvedMath returned HTTP 429. These limitations are disclosed, not treated as positive evidence of novelty.

## Final manuscript

Two Tectonic compilations of the final two-page TeX completed without layout warning. Both pages were rendered and visually inspected. The figure is a vector schematic of the rational polygons and one of the perpendicular crosses, with both caps labelled 18. Final hashes:

- paper.tex: 0174c679a8208d09b5de3c48dfc4aa61a256a46c5926561f36b558624d1637d9
- paper.pdf: e130dd95489351febca390b06d879b7b986041e2c861a926ea3c8f4f046e8d17

Independent review of the construction, definitions, exact formalization, and final PDF is recorded separately in the review accompanying the commit. This is AI-developed research; there is no assertion of human authorship, peer review, or absolute priority.
