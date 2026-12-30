# Erdős #983: prime support in the intermediate range

**Source:** [Erdős, Some applications of graph theory to numbers theory (1970)](https://www.renyi.hu/~p_erdos/1970-20.pdf), pp. 138 and 144; [Erdős problem #983](https://www.erdosproblems.com/983), second question.\
**Status:** Partial; a uniform sharp asymptotic in a broad intermediate-excess range, with a phase transition.

## Statement and result

Write $\pi(n)$ for the number of primes at most $n$. For $\pi(n)<k\le n$, let $f(k,n)$ be the least $r$ such that every $k$-element subset of $\{1,\ldots,n\}$ has more than $r$ members supported on $r$ distinct primes. Erdős asks for estimates when $\pi(n)+1<k=o(n)$.

Put $t=k-\pi(n)$, $L=\log\log n$ and $S=\log(n/t)$. If $\pi(n)<k\le n$, $k=o(n)$ and $S^2/(\log S\log n)\to0$, then

$$f(k,n)\sim\max\left\{Lc,\frac{4S}{\log S}\right\},\qquad c\log c-c+1=S/L,\quad c\ge1.$$

When $t\ge n/(\log n)^C$ eventually for fixed $C>0$, this gives $f(k,n)=(c+o(1))L$. In particular, $f(\lfloor\lambda\pi(n)\rfloor,n)\sim eL$ for fixed $\lambda>1$.

When $S/L\to\infty$, the estimate is $\max\{\frac{S}{\log(S/L)},\frac{4S}{\log S}\}$. For $S\sim L^A$ with fixed $A>1$, the sharp constant on the scale $L^A/\log L$ is $\max\{1/(A-1),4/A\}$, crossing over at $A=4/3$. The full intermediate range remains open here.

## Prior work

Erdős and Straus treated $k=\pi(n)+1$; Erdős also treated fixed positive density. [Price (2026)](https://www.overleaf.com/read/txdtmxbdctvr#0deab3), §3, and [the December 3 answer proposal](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7877) give earlier bounds and a finite inclusion–exclusion profile, including fixed-excess order and a divergent normalized lower bound for $k=o(n)$. The proposal's [draft PR](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7878) contains statements, not Lean proofs. [Left to Solve #262041](https://github.com/lefttosolve2/open-math-agents/pull/262041) gives an exact finite profile and earlier bounds. None gives these asymptotics or the crossover. The October 2025 [forum claim](https://www.erdosproblems.com/forum/thread/983) of a larger lower bound uses a construction containing $q,2q,p,2p$ on only three primes; that construction does not establish its claimed estimate.

## Verification and files

[Lean](lean/main.lean) checks the unified limit, its four specializations and the combinatorial arguments. The unified theorem uses two explicit published premises: [Erdős–Nicolas (1981), Proposition 3, p. 19](https://www.renyi.hu/~p_erdos/1981-34.pdf), for the distinct-prime-factor distribution, and [Mertens (1874), p. 52, (13)](https://doi.org/10.1515/crll.1874.78.46), for the two-sided prime harmonic estimate. The divergent regime needs only Mertens. The prime number theorem is proved in Mathlib.
