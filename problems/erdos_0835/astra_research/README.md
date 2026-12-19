# Erdős #835: Astra research record

**Status: open.** No coloring for any new value of $k>2$, no new exclusion of $k$, and no uniform impossibility proof is claimed here. The original problem asks for a proper $k+1$-coloring of $J(2k,k)$ for some $k>2$, equivalently a large set $LS(k-1,k,2k)$. The first remaining case in this repository is $k=16$. Excluding it alone would not resolve the problem.

This file records AI-assisted exploratory work with GPT-6.3 Astra, with separate review and replay where stated. These results are not Lean formalizations, and no priority over the literature is claimed. See the [existing problem overview](../README.md), [Erdős Problems](https://www.erdosproblems.com/835), and its [discussion](https://www.erdosproblems.com/forum/thread/835).

## Written proofs and reproducible controls

| Result | Scope and limitation | Evidence |
| --- | --- | --- |
| Odd-tail gluing | A proper prescribed region has a unique completion across one odd tail under the stated hypotheses. Multiple gluing steps still need proper intermediate data. | [Proof](odd_tail_gluing.md) |
| Dyck coordinates and a weighted cut | Integral signed extension from Catalan coordinates. Reaching the exact weighted-cut target is equivalent to a coloring; the compressed search remains impractical at $k=16$. | [Proof and counting argument](weighted_dyck_cut.md), [checker](../scripts/check_weighted_dyck_cut.py) |
| Two adjacent predecessor balls | A proper coloring of the specified union determines a full coloring uniquely; finding that proper union remains open. | [Proof](adjacent_centers.md), [small controls](../scripts/check_adjacent_centers.js) |
| Pooled matchings on one link | Cut and mod-2 constraints detect incompatibilities missed by per-color tests. The fractional-versus-parity $k=10$ fixture is an abstract menu, not genuine predecessor data. | [Proof and controls](pooled_link_parity.md), [checker](../scripts/check_pooled_link_parity.js) |
| Affine overlap between two links | Individually completable local neighborhoods can force opposite labels on shared cells. This $k=6$ control is also caught by forced-label propagation and is not a new exclusion. | [Proof and control](cross_core_parity.md), [checker](../scripts/check_cross_core_parity.js) |

Run the three linked checks with `node path/to/script.js` from any directory. The last two include negative controls: incompatible inputs must be rejected by the constraint being tested, while supplied local large sets are verified as positive controls. No local fixture is a full Johnson coloring at a new $k$.

See also the [three-site relabeling obstruction](three_site_relabelings.md). These are partial results: they do not prove existence or nonexistence of a new coloring.
