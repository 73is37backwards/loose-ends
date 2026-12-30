# Erdős #983: prime support in the intermediate range

**Source:** [Erdős, Some applications of graph theory to numbers theory (1970)](https://www.renyi.hu/~p_erdos/1970-20.pdf), pp. 138 and 144; [Erdős problem #983](https://www.erdosproblems.com/983), second question.\
**Status:** Partial; sharp asymptotic in the polylogarithmic-excess range.

## Statement and result

Write $\pi(n)$ for the number of primes at most $n$. For $k>\pi(n)$, let $f(k,n)$ be the least $r$ such that every $k$-element subset of $\{1,\ldots,n\}$ has more than $r$ members supported on $r$ distinct primes. Erdős asks for estimates when $\pi(n)+1<k=o(n)$.

For every fixed $C>0$, if $k=o(n)$ and $t=k-\pi(n)\ge n/(\log n)^C$ eventually, then

$$f(k,n)=(c+o(1))\log\log n,\qquad c\log c-c+1=\frac{\log(n/t)}{\log\log n},\quad c\ge1.$$

In particular, $f(\lfloor\lambda\pi(n)\rfloor,n)\sim e\log\log n$ for every fixed $\lambda>1$. The general range without this lower bound on $t$ remains open here.

## Prior work

Erdős and Straus treated $k=\pi(n)+1$; Erdős also treated fixed positive density. [Price (2026)](https://www.overleaf.com/read/txdtmxbdctvr#0deab3), §3, and [Left to Solve #262041](https://github.com/lefttosolve2/open-math-agents/pull/262041) give earlier bounds or exact finite profiles, not this asymptotic. The October 2025 [forum claim](https://www.erdosproblems.com/forum/thread/983) of a larger lower bound uses a construction containing $q,2q,p,2p$ on only three primes; that construction does not establish its claimed estimate.

## Verification and files

[Lean](lean/main.lean) checks both limits, including the combinatorial upper bound, using two explicit published premises: [Erdős–Nicolas (1981), Proposition 3, p. 19](https://www.renyi.hu/~p_erdos/1981-34.pdf), for the distinct-prime-factor distribution, and [Mertens (1874), p. 52, (13)](https://doi.org/10.1515/crll.1874.78.46), for the prime harmonic sum. The prime number theorem is proved in Mathlib.
