# Pomerance's prime-support deficit conjecture

**Source:** [Pomerance, The Prime Number Graph (1979)](https://doi.org/10.1090/S0025-5718-1979-0514836-7), p. 407, after (5.7).\
**Status:** Proved; the deficit is unbounded even along prime squares.

## Statement and result

For $k>\pi(x)$, let $f(k,x)$ be the least $r$ such that every $k$-element subset of $\{2,\ldots,x\}$ contains $r+1$ integers whose prime factors belong to a set of at most $r$ primes. Here $\pi(x)$ counts primes up to $x$ (also for real cutoffs).

Pomerance asked whether $2\pi(\sqrt{x})-f(\pi(x)+1,x)$ is unbounded. It is: for each $m$ there are arbitrarily large prime squares $x=p^2$ with deficit at least $m$. In fact, if $q$ is the next prime after $p$, then for all sufficiently large $p$,
$$f(\pi(p^2)+1,p^2)\leq \pi(p)+\pi(p^2/q).$$
More strongly, there is a constant $c>0$ such that for every sufficiently large integer $N$, some prime $p$ in $[N,3N]$ has deficit at $p^2$ at least $c\log\log N$. Both results also hold when the set may contain 1.

## Prior work

[Erdős (1970)](https://www.renyi.hu/~p_erdos/1970-20.pdf), pp. 138–141, reports joint work with Straus obtaining the bound $2\pi(\sqrt{x})+1$ and using the cofactor restriction. Pomerance disproved their stronger divergence conjecture on p. 407 in 1979. The prime-gap argument in [Tseng (2026), Propositions 8.5–8.6](https://doi.org/10.5281/zenodo.20045696), applying [Banks, Freiberg and Turnage–Butterbaugh (2015), Corollary 1](https://arxiv.org/abs/1311.7003v3), already gives arbitrarily large prime squares with the corresponding gap/product inequality and Hall deficiency. Our independent argument uses that same arithmetic step; its additional contribution is the finite bound for the different quantity $f$ and the quantitative refinement using [Maynard (2016)](https://arxiv.org/abs/1405.2593v2), proof of Theorems 3.1–3.2. We found no earlier statement of the quantitative deficit estimate or the refined finite bound in the sources searched.

## Verification and files

[Lean](lean/main.lean) checks the finite counting bound, the source formulations and both conclusions, with the published consecutive-prime and isolated-cluster statements as explicit premises. The prime number theorem is used through Mathlib.
