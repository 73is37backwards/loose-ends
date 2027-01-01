# Pomerance's prime-support deficit conjecture

**Source:** [Pomerance, The Prime Number Graph (1979)](https://doi.org/10.1090/S0025-5718-1979-0514836-7), p. 407, after (5.7).\
**Status:** Already known; proved again here and checked in Lean, with a quantitative version for a prime in every interval $[N,3N]$.

## Statement and result

For $k>\pi(x)$, let $f(k,x)$ be the least $r$ such that every $k$-element subset of $\{2,\ldots,x\}$ contains $r+1$ integers whose prime factors belong to a set of at most $r$ primes. Here $\pi(x)$ counts primes up to $x$ (also for real cutoffs).

Pomerance asked whether $2\pi(\sqrt{x})-f(\pi(x)+1,x)$ is unbounded. It is: for each $m$ there are arbitrarily large prime squares $x=p^2$ with deficit at least $m$. In fact, if $q$ is the next prime after $p$, then for all sufficiently large $p$,
$$f(\pi(p^2)+1,p^2)\leq \pi(p)+\pi(p^2/q).$$
More strongly, there is a constant $c>0$ such that for every sufficiently large integer $N$, some prime $p$ in $[N,3N]$ has deficit at $p^2$ at least $c\log\log N$. Both results also hold when the set may contain 1.

## Prior work

[AfwAllah (21 December 2026)](https://github.com/srfahd/erdos-983/blob/48455b78b50286a9c09e9be4a62df406cd161303/proof.md), Theorem 2, proved the conjecture first, nine days before this page. Maier's theorem gives there a deficit larger than any fixed power of $\log x$ for arbitrarily large $x$, by a bound of the same kind as the one above. What this page adds is a different proof, its formalization, and the bound $c\log\log N$ at some prime of every interval $[N,3N]$ with $N$ large.

[Erdős (1970)](https://www.renyi.hu/~p_erdos/1970-20.pdf), pp. 138–141, reports joint work with Straus obtaining the bound $2\pi(\sqrt{x})+1$ and using the cofactor restriction. Pomerance disproved their stronger divergence conjecture on p. 407 in 1979. The prime-gap argument in [Tseng (2026), Propositions 8.5–8.6](https://doi.org/10.5281/zenodo.20045696), applying [Banks, Freiberg and Turnage–Butterbaugh (2015), Corollary 1](https://arxiv.org/abs/1311.7003v3), already gives arbitrarily large prime squares with the corresponding gap/product inequality and Hall deficiency. The proof here uses that same step, together with [Maynard (2016)](https://arxiv.org/abs/1405.2593v2), proof of Theorems 3.1–3.2, for the quantitative version.

## Verification and files

[Lean](lean/main.lean) checks the finite counting bound, the source formulations and both conclusions, with the published consecutive-prime and isolated-cluster statements as explicit premises. The prime number theorem is used through Mathlib.
