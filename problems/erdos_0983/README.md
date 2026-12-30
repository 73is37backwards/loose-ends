# Erdős #983: prime support in the intermediate range

**Source:** [Erdős, Some applications of graph theory to number theory (1970)](https://www.renyi.hu/~p_erdos/1970-20.pdf), pp. 138 and 144; [Erdős problem #983](https://www.erdosproblems.com/983), second question.\
**Status:** Partial; sharp asymptotics and logarithmic growth in broad, complementary ranges.

## Statement and result

For $\pi(n)<k\le n$, let $f(k,n)$ be the least $r$ such that every $k$-element subset of $\{1,\ldots,n\}$ has more than $r$ members supported on $r$ distinct primes. Erdős asks for estimates when $\pi(n)+1<k=o(n)$. Here $k=k(n)$, with $\pi(n)<k\le n$ eventually, and all limits are as $n\to\infty$.

Put $t=k-\pi(n)$, $X=\log n$, $L=\log X$, $S=\log(n/t)$ and $H=S^2/X$. If $k=o(n)$ and $H/\log S\to0$, then
$$f(k,n)\sim\max\left\{Lc,\frac{4S}{\log S}\right\},\qquad c\log c-c+1=S/L,\quad c\ge1.$$
In particular $f(\lfloor\lambda\pi(n)\rfloor,n)\sim eL$ for fixed $\lambda>1$. For $S\sim L^A$, $A>1$, the sharp constant on the scale $L^A/\log L$ is $\max\{1/(A-1),4/A\}$, with crossover at $A=4/3$.

For $k=o(n)$ and $S=o(X)$, the unified logarithmic asymptotic is
$$\log f(k,n)\sim\max\{\log L,\log S,H/4\}.$$
This holds without any regularity or convergence assumption on $S/L$ or $H/L$. In particular:
- If $H/L\to\infty$, then $\log f(k,n)\sim H/4$.
- If $H/L\to\gamma\in(0,\infty)$, then $\log f(k,n)/L\to\max\{1/2,\gamma/4\}$.

The critical crossover is at $\gamma=2$. This covers $t=n^{1-o(1)}$ in the sparse intermediate range. The full question remains open; the unified formula is logarithmic, not an asymptotic equivalent for $f$ itself.

## Prior work

Erdős and Straus treated $k=\pi(n)+1$; Erdős also treated fixed positive density. The [December 3 answer proposal](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7877) and [Left to Solve #262041](https://github.com/lefttosolve2/open-math-agents/pull/262041) give earlier bounds and finite profiles, not these asymptotics. [Price (2026), §3, (8)–(11)](https://www.overleaf.com/read/txdtmxbdctvr#0deab3) gives earlier boundary and prime-factor tail bounds, not these asymptotics (inspected on 30 December; the public link was inaccessible during a later refresh). Priority remains provisional. The [December 3 draft PR](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7878) contains statements, not Lean proofs. The October 2025 [forum claim](https://www.erdosproblems.com/forum/thread/983) has a construction containing $q,2q,p,2p$ on only three primes.

The random hypergraph lower-bound method follows [Paterson–Stinson–Wei (2009)](https://doi.org/10.3934/amc.2009.3.13) ([author preprint](https://cs.uwaterloo.ca/~dstinson/papers/batchcodes-revised.pdf), §3.3) and related [sparse batch-code](https://arxiv.org/abs/1206.1996v4) work; here the prime-product family has growing uniformity. The upper bound samples small prime support and views the two largest remaining distinct prime factors as a labelled bipartite multigraph. Short subgraphs with one more edge than vertices yield witnesses at the sharp logarithmic scale, using a self-contained labelled-multigraph version of a [standard bicycle bound](https://arxiv.org/abs/2302.01212v2) (Hsieh–McKenzie–Mohanty–Paredes, Theorem 7.4). The original paper (p. 142) already uses prime–cofactor grids for fixed positive density; prime-pair graphs also occur in [Jing–Mudgal (2024), §4](https://arxiv.org/abs/2203.13174). Neither the prime-factor graph representation nor the short-cycle method is claimed as new.

## Verification and files

[Lean](lean/main.lean) checks the sharp asymptotic, its specializations, and the sharp logarithmic limits. The two explicit published premises are [Erdős–Nicolas (1981), Proposition 3](https://www.renyi.hu/~p_erdos/1981-34.pdf) for the fixed-shape rate and [Mertens (1874), (13)](https://doi.org/10.1515/crll.1874.78.46) for the prime harmonic estimate. The wider logarithmic limits when $S/L\to\infty$ use only Mertens; the prime number theorem is formalized in Mathlib.
