# Erdős–Rényi–Sós's sparse diameter problem

**Source:** [Erdős, Rényi and Sós, *On a problem of graph theory* (1966), Problem 3, p. 235](https://www.renyi.hu/~p_erdos/1966-06.pdf#page=21).\
**Status:** Refuted; sharp universal coefficient at diameter three.

## Statement and result

For each fixed integer $d\ge3$, the question asks whether finite simple graphs can have order $n\to\infty$, diameter $d$, maximum degree $k\sim c n^{1/(d-1)}$ for some fixed $c>0$, and $E\sim n^2/k^{d-1}$ edges. The answer is no for every $d\ge3$ and every $c>0$: for every such sequence (even with diameter at most $d$ and maximum degree at most $k$),

$$\liminf\frac{E k^{d-1}}{n^2}\ge\frac{11+5\sqrt5}{4}>1.$$

At $d=3$ this coefficient is attained asymptotically by a clique with private leaves on each vertex, in the golden-ratio proportion. That sequence has $c\approx2.06$; sharpness is not claimed for other $c$ or larger diameters.

## Prior work

The original paper (p. 228) already used the clique-and-leaves construction with equal proportions, which gives coefficient $6$. [Füredi (1990), p. 334](https://www.renyi.hu/~furedi/PUBS3/furedi_106_minimal-diameter-3-graphs.pdf#page=2) reports Bollobás's 1978 lower factor $2(1-n^{-1/7})$ for diameter three and $0<c<0.1$, which already gave a negative answer in that range (for $c>1$ connectivity alone does), and proves exact porcupine optimality for $k\ge(4/\sqrt3)\sqrt n-2$. The golden-proportion sequence lies inside Füredi's stated open interval. His full finite conjecture is not settled here. No earlier matching universal coefficient was found; Bollobás's 1971 chapter and relevant 1978 book pages were inaccessible.

## Verification and files

[Lean](lean/main.lean) checks the finite ordered-pair estimate, the asymptotic lower bound and refutation, and the explicit sharp sequence of diameter-three graphs, with no external mathematical premises.
