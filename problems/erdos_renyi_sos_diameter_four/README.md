# Erdős–Rényi–Sós's minimum-edge problem at diameter four

**Source:** [Erdős, Rényi and Sós, *On a problem of graph theory* (1966), Problem 4, p. 235](https://www.renyi.hu/~p_erdos/1966-06.pdf#page=21).\
**Status:** Proved; sharp leading asymptotic.

## Statement and result

Let $F_d(n,k)$ be the minimum number of edges of a simple undirected graph on $n$ vertices with maximum degree exactly $k$ and diameter at most $d$. Problem 4 asks for the asymptotic behaviour of $F_4(k^2+2,k)-k^2$. For every integer $k\ge60$,

$$k^2+k-500k^{2/3}\le F_4(k^2+2,k)\le k^2+k+3.$$

Consequently $F_4(k^2+2,k)-k^2\sim k$. The lower bound counts incidences between parents of degree-one vertices and high-degree vertices in the remaining core. If many parents share one neighbour, a connected edge-deletion argument instead gives the required cycle rank. The error term is not optimized, and the exact minimum is not determined.

## Prior work

The [original paper, Theorem 5, p. 232](https://www.renyi.hu/~p_erdos/1966-06.pdf#page=18), already uses the leaf-deleted core and establishes a fourth-root lower bound. [Katona (1976), p. 418](https://real-eod.mtak.hu/16579/1/AkademiaiKiado_005244.pdf#page=422), reports Bollobás's 1971 improvement to $k^2+\sqrt{k}/2\le F_4(k^2+2,k)\le k^2+k$; the full 1971 article was inaccessible. No earlier matching leading asymptotic was found. The formal upper bound reconstructs the original 1966 construction (p. 233), not a new improvement.

## Verification and files

[Lean](lean/main.lean) checks the finite lower and upper estimates, attainment of the minimum for $k\ge8$, and the asymptotic limit, with no external mathematical premises.
