# Erdős #983: prime support in the intermediate range

**Source:** [Erdős, Some applications of graph theory to number theory (1970)](https://www.renyi.hu/~p_erdos/1970-20.pdf), pp. 138 and 144; [Erdős problem #983](https://www.erdosproblems.com/983), second question.\
**Status:** Partial; sharp logarithmic asymptotics throughout the sparse intermediate range.

## Statement and result

For $\pi(n)<k\le n$, let $f(k,n)$ be the least $r$ such that every $k$-element subset of $\{1,\ldots,n\}$ has more than $r$ members supported on $r$ distinct primes. Erdős asks for estimates when $\pi(n)+1<k=o(n)$. Here $k=k(n)$, with $\pi(n)<k\le n$ eventually, and all limits are as $n\to\infty$.

Put $t=k-\pi(n)$, $X=\log n$, $L=\log X$, $S=\log(n/t)$ and $H=S^2/X$. If $k=o(n)$ and $H/\log S\to0$, then
$$f(k,n)\sim\max\left\{Lc,\frac{4S}{\log S}\right\},\qquad c\log c-c+1=S/L,\quad c\ge1.$$
In particular $f(\lfloor\lambda\pi(n)\rfloor,n)\sim eL$ for fixed $\lambda>1$. For $S\sim L^A$, $A>1$, the sharp constant on the scale $L^A/\log L$ is $\max\{1/(A-1),4/A\}$, with crossover at $A=4/3$.

For $1/2<a<1$, define
$$\Psi(a)=\max_{d\in\mathbb N,\ d\ge3}\frac{1-a-1/d}{d-2}.$$
The full exponent profile is
- $\Phi(a)=1/2$ for $0\le a\le1/3$;
- $\Phi(a)=(5-9a)/4$ for $1/3\le a\le7/15$;
- $\Phi(a)=2/3-a$ for $7/15\le a\le1/2$;
- $\Phi(a)=\Psi(a)$ for $1/2<a<1$.
For any fixed $0\le\alpha<1$ and $t=n^{\alpha+o(1)}$, we prove $\log f(k,n)/\log n\to\Phi(\alpha)$. In the whole range $k=o(n)$, without any convergence assumption on $t$ or the parameter ratios, we have
$$\log f(k,n)\sim\max\{\log L,\log S,X\Phi(1-S/X)\}.$$
Here $\Phi(1)=0$ by continuity. Since $\Psi(1-\delta)\sim\delta^2/4$ as $\delta\to0^+$, the formula specializes to $\log f\sim\max\{\log L,\log S,H/4\}$ if $S=o(X)$. If $H/L\to\gamma>0$, then $\log f/L\to\max\{1/2,\gamma/4\}$. This determines the leading logarithmic asymptotic throughout the range posed by Erdős; a multiplicative asymptotic equivalent for $f$ itself outside the narrower range remains open.

## Prior work

Erdős and Straus treated $k=\pi(n)+1$; Erdős also treated fixed positive density. The [December 3 answer proposal](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7877) and [Left to Solve #262041](https://github.com/lefttosolve2/open-math-agents/pull/262041) give earlier bounds and finite profiles, not these asymptotics. [Price (2026), §3, (8)–(11)](https://www.overleaf.com/read/txdtmxbdctvr#0deab3) gives earlier boundary and prime-factor tail bounds, not these asymptotics (inspected on 30 December; the public link was inaccessible during a later refresh). Priority remains provisional. The [December 3 draft PR](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7878) contains statements, not Lean proofs. The October 2025 [forum claim](https://www.erdosproblems.com/forum/thread/983) has a construction containing $q,2q,p,2p$ on only three primes.

The random hypergraph lower-bound method follows [Paterson–Stinson–Wei (2009)](https://doi.org/10.3934/amc.2009.3.13) ([author preprint](https://cs.uwaterloo.ca/~dstinson/papers/batchcodes-revised.pdf), §3.3) and related [sparse batch-code](https://arxiv.org/abs/1206.1996v4) work; here the prime-product family uses growing uniformity or growing support size at fixed degree. The upper bound samples small prime support and views the two largest remaining distinct prime factors as a labelled bipartite multigraph. Short subgraphs with one more edge than vertices yield witnesses at the sharp logarithmic scale, using a self-contained labelled-multigraph version of a [standard bicycle bound](https://arxiv.org/abs/2302.01212v2) (Hsieh–McKenzie–Mohanty–Paredes, Theorem 7.4). The original paper (p. 142) already uses prime–cofactor grids for fixed positive density; prime-pair graphs also occur in [Jing–Mudgal (2024), §4](https://arxiv.org/abs/2203.13174). For polynomial excess, pairing integers within each largest-prime fibre uses the standard [Harris correlation inequality (1960)](https://doi.org/10.1017/S0305004100034241), with a separate two-stage pairing argument for high primes. For smaller excess, four-prime hyperedges are stretched into paths with private prime labels; the matching upper bound contracts a maximal separated-root forest before weighted selection (compare [Hutchinson–Miller 1986, Lemma 5](https://www.cs.cmu.edu/afs/cs/user/glmiller/www/Publications/Papers/HutchinsonMiller86.pdf) for a classical separated-center argument). The graph and probability tools themselves are not claimed as new.

## Verification and files

[Lean](lean/main.lean) checks the sharp asymptotic, its specializations, the sharp logarithmic limits, the exact polynomial exponent for all fixed exponents below one, and the full oscillating logarithmic equivalent. The two explicit published premises are [Erdős–Nicolas (1981), Proposition 3](https://www.renyi.hu/~p_erdos/1981-34.pdf) for the fixed-shape rate and [Mertens (1874), (13)](https://doi.org/10.1515/crll.1874.78.46) for the prime harmonic estimate. The wider logarithmic limits when $S/L\to\infty$ and the polynomial limit use only Mertens; the prime number theorem is formalized in Mathlib.
