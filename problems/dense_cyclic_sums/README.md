# Lu–Wang–Zhang: dense cyclic rearrangements

**Source:** [Lu, Wang and Zhang (2026), arXiv:2612.44549v1](https://arxiv.org/abs/2612.44549v1), §8.3, p. 27, Conjecture 8.13.\
**Status:** Proved, the full asymptotic conjecture.

## Statement and result

For every $\varepsilon>0$ and all sufficiently large $n$, let $1\le k<n$ and let $x_1,\ldots,x_k$ be elements of $\mathbb Z_n$, with at least $(1/2+\varepsilon)n$ distinct values. For every $k$-element subset $Y\subseteq\mathbb Z_n$, can $Y$ be ordered so that all sums $x_i+y_i$ are distinct?

Yes, uniformly in $k$, the sequence and $Y$. The threshold $1/2$ is asymptotically sharp by the source's even-subgroup example. The proof rounds a fractional matching by treating the most repeated translations in bounded Cayley clusters, then absorbs the remaining vertices using an output reserve or, near full size, a charge-compatible output set and a core of distinct-label helpers.

## Prior work

[Müyesser–Pokrovskiy (2025)](https://doi.org/10.1007/s00222-025-01328-x), Theorem 1.4, treats distinct input sets. [Hou–Hu–Wang](https://arxiv.org/abs/2612.18393) and [Di–Peng](https://arxiv.org/abs/2612.26628) allow repetitions with consecutive $Y$. The source's Corollary 8.11 uses a larger support threshold and prescribed output. The prime-modulus case is classical. A [second proof](https://github.com/2217173240/open-math-draft/tree/706dc3e/proofs/lu-wang-zhang-distinct-sums-lean4), whose Lean formalization claimed no external premises, appeared later, on 31 December 2026 at 02:29 UTC, about 22 hours after [our pull request](https://github.com/73is37backwards/loose-ends/pull/159). No earlier proof was found.

## Verification and files

[Lean](lean/main.lean) checks the source statement and all new matching, rounding and absorption steps, with explicit general premises: finite LP duality (source Proposition 2.6), Kahn's matching theorem (source Theorem 2.7), [McDiarmid's bounded-differences inequality](https://doi.org/10.1017/CBO9781107359949.008), the source's distinct-label partner lemma (7.1), and the uniform robust bipartite template (Lemma 2.16). Their proofs are not included.
