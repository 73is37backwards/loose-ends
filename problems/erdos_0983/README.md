# Erdős #983: prime support in the intermediate range

**Source:** [Erdős, Some applications of graph theory to number theory (1970)](https://www.renyi.hu/~p_erdos/1970-20.pdf), pp. 138 and 144; [Erdős problem #983](https://www.erdosproblems.com/983), second question.\
**Status:** Partial; sharp logarithmic asymptotics throughout the sparse intermediate range.

## Statement and result

For $\pi(n)<k\le n$, let $f(k,n)$ be the least $r$ such that every $k$-element subset of $\{1,\ldots,n\}$ has more than $r$ members supported on $r$ distinct primes. Erdős asks for estimates when $\pi(n)+1<k=o(n)$.

Put $t=k-\pi(n)$, $X=\log n$, $L=\log X$ and $S=\log(n/t)$. Whenever $k=k(n)>\pi(n)$ eventually and $k=o(n)$, with no regularity assumption on $t$,
$$\log f(k,n)\sim\max\{\log L,\log S,X\Phi(1-S/X)\},$$
where $\Phi(1)=0$ and
- $\Phi(a)=1/2$ for $0\le a\le1/3$;
- $\Phi(a)=(5-9a)/4$ for $1/3\le a\le7/15$;
- $\Phi(a)=2/3-a$ for $7/15\le a\le1/2$;
- $\Phi(a)=\max_{d\in\mathbb N,\ d\ge3}\frac{1-a-1/d}{d-2}$ for $1/2<a<1$.

In particular, $\log f(k,n)/\log n\to\Phi(\alpha)$ if $t=n^{\alpha+o(1)}$ with $0\le\alpha<1$ fixed.

If also $S^2/(X\log S)\to0$, then $f$ itself is determined:
$$f(k,n)\sim\max\left\{Lc,\frac{4S}{\log S}\right\},\qquad c\log c-c+1=S/L,\quad c\ge1.$$
For example, $f(\lfloor\lambda\pi(n)\rfloor,n)\sim eL$ for fixed $\lambda>1$. Between this range and $t=o(\pi(n^{1/3}))$, a multiplicative asymptotic for $f$ remains open.

## Prior work

Erdős and Straus treated $k=\pi(n)+1$, and Erdős treated fixed positive density. [AfwAllah (21 December 2026)](https://github.com/srfahd/erdos-983/blob/48455b78b50286a9c09e9be4a62df406cd161303/proof.md) proved that $f\sim2\pi(\sqrt n)$ exactly when $t=o(\pi(n^{1/3}))$, and bounded $f$ on both sides when $t\asymp\pi(n^{1/3})$. That already gives $\Phi(a)=1/2$ for $a<1/3$, in a sharper form; the rest is new here. [Price (2026), §3](https://www.overleaf.com/read/txdtmxbdctvr#0deab3), an [answer proposal](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7877) and [Left to Solve #262041](https://github.com/lefttosolve2/open-math-agents/pull/262041) give earlier bounds and finite profiles, not these asymptotics. A construction in the [forum](https://www.erdosproblems.com/forum/thread/983) contains $q,2q,p,2p$, four members on three primes, so it does not give its claimed bound. No earlier proof of the remaining limits was found.

The tools are known: the random hypergraph method of [Paterson–Stinson–Wei (2009)](https://doi.org/10.3934/amc.2009.3.13) and later [batch codes](https://arxiv.org/abs/1206.1996v4), a [bicycle bound](https://arxiv.org/abs/2302.01212v2) (Theorem 7.4), prime–cofactor graphs (Erdős, p. 142; [Jing–Mudgal, §4](https://arxiv.org/abs/2203.13174)), [Harris correlation (1960)](https://doi.org/10.1017/S0305004100034241) and [separated centers](https://www.cs.cmu.edu/afs/cs/user/glmiller/www/Publications/Papers/HutchinsonMiller86.pdf) (Hutchinson–Miller, Lemma 5). What is new is their combination with prime-product hypergraphs, four-prime edges stretched into paths, and the resulting sharp limits.

## Verification and files

[Lean](lean/main.lean) checks the limits above. The prime-harmonic estimate of Mertens is now derived from the [Erdős–Sárközy development](../erdos_sarkozy_divisor_constant/lean/Mertens.lean); the prime number theorem comes from Mathlib. Seven of the thirteen headline theorems, including the fixed-exponent limit, have no external mathematical premises. The other six explicitly use [Erdős–Nicolas (1981), Proposition 3](https://www.renyi.hu/~p_erdos/1981-34.pdf), on integers with many prime factors.
