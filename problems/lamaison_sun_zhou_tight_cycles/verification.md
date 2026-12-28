# Verification record

## Scope and candidate selection

- Source: Lamaison–Sun–Zhou, [arXiv:2612.14943v1](https://arxiv.org/html/2612.14943v1), §7, Problem 7.1. The source asks for the equality at every integer $k\ge5$, every residue $1\le r\le k-1$, and every $\ell\ge k+2$ congruent to $r$ modulo $k$.
- Result: the same equality for $k\ge 2^{120\cdot512}$ and every admissible length. The same stack proves all coprime lengths for $k\ge1321$, all admissible lengths for prime $k\ge1321$, and all nondivisible lengths $\ell\ge k^2$ for $k\ge1321$. This is a strict, infinite-range partial solution, not a proof for all $k\ge5$. It eliminates the length threshold of Theorem 1.1 at every sufficiently large uniformity, which is the substantial advance. The threshold on uniformity is not optimized.
- Prior work and dated source checks: [priority record](notes/priority.md). The published lower bound, palette equivalence, homomorphism closure and the source's earlier local obstructions and charging strategy are credited. No absolute priority is claimed.

## Mathematical review and correspondence

Independent reviewers reconstructed the kernel extraction, the coprime and both noncoprime constructions, all rank and window counts, the small/large family selection and cardinal bounds, Euler's identities, the final exact deficit compensation, and the density interface. Corrections checked in the final proof include the conditional mass quantifier (exclude the fixed coordinate from the projection constraints), the telescoping floor count for chain segments, choosing parameter families before the core is extracted, the distinction between ordinary and physical order, and the final wrap at residue two. The large-divisor scale choice avoids the tiny positions and the two exact extreme ranks simultaneously; a good neighborhood is chosen disjoint from the bad-coordinate set even for unrelated input sets. Endpoints of the actual orders are verified, not assumed as abstract tape certificates.

The independent final interface review checks that each builder is realized by a finite family of actual cyclic vertex orders. There is no existential-family hypothesis in the headline bound and no unproved new mathematical premise. The finite palette model uses the source's actual ordered deleted-vertex ranks and a single coloring of the shadow faces; `admits_of_consecutive` proves compatibility suffices because the shared faces of distinct edges are exactly the consecutive ones. The mass is the source's normalized product-weight mass over arbitrary finite nonempty color sets. The written [proof note](notes/proof.md) explains the argument, including the distinction between the qualitative motivation and the effective parameters used in Lean.

## Formal coverage

The repository entry point is [lean/main.lean](lean/main.lean). The exact new theorem in [FSResult.lean](lean/FSResult.lean) is `LSZTightCycles.GeneralCycle.fs_all_minimal_palette_bound`, with `k,r : ℕ`, `2^(120*512) ≤ k`, `2 ≤ r` and `r < k ∨ r = k+1`. The conclusion is `PaletteBound (k+r) k ... (tcDelta k)`. Here:

- [GCDensityBridge.lean](lean/GCDensityBridge.lean) defines `PaletteBound` for every finite nonempty color type, every finite set of admissible tuples, and every normalized nonnegative real weight, assuming the palette does not admit the actual cycle.
- [GCRankTape.lean](lean/GCRankTape.lean) defines an injective rank order and a single consistent coloring of actual shadow faces, using the cycle geometry in [GCGeometry.lean](lean/GCGeometry.lean). [TCMass.lean](lean/TCMass.lean) defines the weighted mass and [TCArithmetic.lean](lean/TCArithmetic.lean) defines the explicit real-valued constant.
- `fsActualSmallBuilder` and `fsActualLargeBuilder` discharge the two finite family interfaces. In particular neither the favorable ordered-pair property nor any abstract rank-order existence is assumed. The coprime case is proved separately. The minimum admissible representative of residue 1 is $2k+1$, not $k+1$.

`LSZTightCycles.GeneralCycle.fs_full_uniform_turan_density` concludes `d l = tcDelta k` for every $\ell\ge k+2$ with $k\nmid\ell$, for a real-valued function `d` satisfying three explicit published implications:

1. The palette implication for `d n ≤ tcDelta k` comes from Theorem 2.2 and Lemma 2.6 of the source; it identifies the density with the supremum of the Lagrangians of avoiding palettes.
2. The lower bound for every nondivisible length is Lemma 3.1 of the source.
3. `CCClosure` in [CCTransfer.lean](lean/CCTransfer.lean) is the closure of sharp equality under $b\mapsto tb+sk$, for $b>k$, $t\ge1$, $s\ge0$, with nondivisible target length. For actual densities, Corollary 2.5 gives the corresponding palette-coloring implication. Contraposition and the characterization give the upper bound at the target, and Lemma 3.1 gives the matching lower bound.

The analytic definition of uniform Turán density and the three published ingredients are not separately re-formalized. The new finite palette argument and the arithmetic/logic of transfer are formalized. The headline declarations and smaller-threshold corollaries (`fs_coprime_minimal_palette_bound`, `fs_coprime_uniform_turan_density`, `fs_prime_uniform_turan_density`, and `fs_quadratic_uniform_turan_density`) are registered in the repository axiom audit. The latter three combine the archived coprime palette bound with `density_minima_from_palette` and the corresponding published-transfer deduction in `GCDensityBridge.lean`.

## Reproduction

Use the repository-pinned Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and the exact `lake-manifest.json`.

```sh
lake exe cache get
lake build problems.lamaison_sun_zhou_tight_cycles.lean.main
lake env lean .github/axioms.lean
python3 problems/lamaison_sun_zhou_tight_cycles/scripts/check_even_short_tapes.py
python3 problems/lamaison_sun_zhou_tight_cycles/scripts/check_coprime_tapes.py
python3 problems/lamaison_sun_zhou_tight_cycles/scripts/check_large_blocks.py
```

All three Python checks passed: 353,650 exact instances of the even-uniformity length-$k+2$ orders, 5,676 exact instances of the coprime minimum-length orders for $3\le k\le26$, and 540 exact large-divisor block layouts with quotient size $2\le K\le12$. Each rejects a deliberately mutated order. These independent finite sanity checks are not universal proofs.

The archived standalone versions of these 154 transitive source modules passed a cold pinned-toolchain build with warnings treated as errors and a complete audit of 5,211 owned kernel declarations (4,744 theorem-info records, compiler-only names counted separately): only `propext`, `Classical.choice`, and `Quot.sound` occurred. The repository-integrated versions modify only import paths, the common namespace prefix relocation of the headline `#print axioms` commands, and removal of trailing whitespace. Three short corollary wrappers and the main import module are added separately. An independent reverse-normalization verified that all 154 files match the audited originals exactly before the purely mechanical removal of trailing whitespace.

The final integrated source passed a separate pinned-toolchain build of all 156 modules (154 archived modules, the corollary module, and the final main entry point) with `warningAsError=true`. The six explicit headline axiom requests passed the repository's `check_axioms.py` against the actual Lean output. The site quick checks passed, including the complete 96-problem catalog and new entry. The local published-site test could not start a browser because the Chromium wrapper has no executable installed; the GitHub site workflow is required to complete that check.

## Release gates

- 0–1 (candidate and priority): see the scope comparison and dated priority note.
- 2 (mathematics): independent reconstruction and review above; no unresolved objections after correction.
- 3 (formal and computational): the six headline theorem types and explicit hypotheses are compared above. The integrated build and six standard-axiom reports passed; exact-head CI is required before merge.
- 4 (manuscript): unsigned result, written proof in `notes/`, so the signed-paper/PDF gate is not applicable under `PAPERS.md`. No authorship is assigned.
- 5 (release): the pull request records the changed-file and CI checks; it is not a request to merge before those pass.
