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

## Earlier and parallel work: leads and limits

See the [expanded research ledger](research_ledger.md) and the [written three-site relabeling obstruction](three_site_relabelings.md).

The following is a catalogue of research directions, not a list of theorems established by this branch. Items without a linked full proof or certificate below should not be cited as results.

- **Quotients and monodromy.** A folded $k=16$ analysis gives restrictions on candidate intermediate block sizes, and searches tested regular and three-sheet quotients. Restrictions on intermediate factors do not rule out primitive monodromy.
- **Spin support and coding.** Binary orientation/support estimates and self-dual-code coset controls constrain a proposed encoding. They do not prove that every hypothetical coloring comes from such a code.
- **Algebraic and polynomial.** Work splits into modular rank and degree constraints, low-order exchange moments, and restrictions on near-MDS or other linear constructions. No representation theorem reduces arbitrary colorings to those constructions. The nonlinear power-sum classification remains separate from an existence proof.
- **Covariance and interpolation.** Averaged positive-semidefinite two-site models, pointwise real palette interpolation, and signed integral lifts test different conditions. The real and integral constructions are separate, not a simultaneous solution. Higher signed moment tables do not establish nonnegative mixed-label completeness.
- **Trade distances and cut gaps.** Minimum distance and a forbidden range for *nonzero* defects can help certify a sufficiently good witness. They do not prove the exact target is unattainable. No near-target witness is asserted.
- **Cross-palette and rigidity.** Connectivity and sign-cut arguments couple several classes or recover site structure under additional hypotheses. They constrain candidates, but no universal contradiction has been derived.
- **Construction and local compatibility.** Single-center last-shell completion, sparse prediction, cyclic and derived designs, and local parity filters reduce or test parts of a putative coloring. Neither a proper global predecessor nor an obstruction forced at every admissible $k$ is known from this work. Derived designs are necessary conditions, not in general equivalent to the original problem.

The useful next test is a common obstruction forced across many genuine overlaps, or an explicit proper precursor that extends at some admissible $k>2$. Enlarging the catalogue of incompatible local fixtures alone does not close either route.
