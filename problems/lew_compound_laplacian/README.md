# Lew: growth of the compound-Laplacian excess

**Source:** Alan Lew, [An approximate version of Brouwer’s Laplacian conjecture](https://arxiv.org/abs/2601.17575v1) (2026), Problem 7.2.\
**Status:** Partial; the sharp asymptotic order is determined, but the exact extremal function remains open.

## Statement and result

For a finite simple graph $G$ on $n$ vertices and $1\le k\le n$, let $M_k(G)=L(G)^{[k]}-D_k(G)$, where $L^{[k]}$ is the $k$th additive compound of the graph Laplacian and the diagonal entry $D_k(G)_{S,S}$ counts edges induced by the $k$-set $S$. Lew asks for the least universal upper bound $f(k)$ on the excess $\lambda_{\max}(M_k(G))-|E(G)|$, over all such graphs.

We prove the unrestricted bound
$$\lambda_{\max}(M_k(G))-|E(G)|\le25k^{4/3}.$$

An explicit graph construction yields $f(k)\ge k^{4/3}/256$ for every $k\ge32$, so $f(k)=\Theta(k^{4/3})$. Neither the exact function nor the optimal leading constant is determined.

## Prior work

[Bakshi–Basu–Kothari–Li, Proposition 4.6](https://arxiv.org/abs/2605.14994v2) obtained an unrestricted $O(k^{3/2})$ bound. [Liu, Corollary 5.1](https://doi.org/10.5281/zenodo.23251739) established the order $k^{4/3}$ for decomposable states and left the unrestricted upper bound open. The new contribution is the general upper bound, using particle–hole duality and finite random conditioning; the lower order is prior. The conditioning technique has precedents in correlation rounding, including [Brandão–Harrow](https://arxiv.org/abs/1310.0017). No earlier equivalent unrestricted upper bound was located; priority is not guaranteed.

## Verification and files

[Lean](lean/main.lean) checks the original matrix entry by entry, the unrestricted spectral estimate, the independent Walsh-graph lower witness, and the precise supremum and least-bound formulations. All mathematical steps are formalized with the standard axioms only, without external mathematical premises.
