# Uniform Turán densities of tight cycles for sufficiently large uniformity

**Source:** Ander Lamaison, Guowei Sun and Wenling Zhou, *Uniform Turán densities of tight cycles in hypergraphs* (2026), §7, Problem 7.1 ([arXiv:2612.14943v1](https://arxiv.org/abs/2612.14943v1)).\
**Status:** Partial solution: proved for every sufficiently large uniformity and all admissible cycle lengths. Lean checks the new finite palette theorem and the transfer using explicit published density premises.

## Statement and result

The $k$-uniform tight cycle $C_\ell^{(k)}$ has $\ell$ cyclically ordered vertices and edges consisting of $k$ consecutive vertices. Problem 7.1 asks for its $(k-2)$-uniform Turán density for every $k\ge5$, $\ell\ge k+2$ with $k\nmid\ell$. We prove

$$\pi_{k-2}(C_\ell^{(k)})=\frac{(k-1)^{k-1}}{k^k}$$

for every $k\ge 2^{61440}$ and every such $\ell$. The same proof establishes the equality already for $k\ge1321$ when $\gcd(k,\ell)=1$, in particular at all admissible lengths for prime $k\ge1321$, and at every nondivisible length $\ell\ge k^2$ for arbitrary $k\ge1321$. The bound for all lengths without coprimality is explicit but deliberately not optimized; Problem 7.1 is not settled in full.

## Prior work

The source proves the equality for sufficiently long cycles at each fixed uniformity, together with the lower bound and the palette framework used here. The new upper bound holds already at the shortest admissible lengths in every nonzero residue class, including the noncoprime cases. The source's homomorphism closure then removes the length restriction. No earlier equivalent was located in the bounded [Archived priority search](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/lamaison_sun_zhou_tight_cycles/notes/priority.md); absolute priority is not asserted.

## Verification and files

The Lean source manifest is `lean-sources.sha256`; the archived proof and priority records remain historical evidence.

- [Archived proof note](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/lamaison_sun_zhou_tight_cycles/notes/proof.md) and [Lean entry point](lean/main.lean).
- [Archived verification record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/lamaison_sun_zhou_tight_cycles/verification.md), [headline theorems](lean/FSResult.lean), and [smaller-threshold corollaries](lean/Corollaries.lean).
- The new finite weighted palette bound has no external premises. The density conclusion is a Lean deduction from the published palette characterization (Theorem 2.2 and Lemma 2.6), lower bound (Lemma 3.1), and homomorphism closure (Corollary 2.5). The analytic definition of uniform Turán density and these results are not independently formalized here.
