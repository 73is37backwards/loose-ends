# Technical notes: Erdős #176: discrepancy of k-term progressions

[Problem overview](README.md)

Source: [erdosproblems.com/176](https://www.erdosproblems.com/176), from Erdős and Graham (1980) and earlier papers of Erdős. The [1963 paper, p. 32](https://users.renyi.hu/~p_erdos/1963-15.pdf) uses an absolute, non-strict threshold. The [1979 text, p. 331](https://www.renyi.hu/~p_erdos/1979-07.pdf) displays a signed strict inequality, although its prose treats the two classes symmetrically; the meaningful strict absolute-value version is equivalent to our non-strict version after rounding to the next admissible integer. We use the modern absolute, non-strict convention throughout.

Let $N(k,\ell)$ be the least $N$ such that every $f\colon\{1,\dots,N\}\to\{-1,1\}$ has a $k$-term arithmetic progression $P$ with $|\sum_{n\in P}f(n)|\ge\ell$. The problem asks for good upper bounds. In particular, is $N(k,ck)\le C^k$, and what about $N(k,2)$ and $N(k,\sqrt k)$? Erdős and Graham wrote that "no decent bound" was known even for $N(k,2)$.

**Our contribution is separate and partial.** For fixed $0<c<1$, $N(k,c\sqrt k)=O_c(k^2)$. In particular, $p^2-p+2\le N(p,2)\le 2p^2+2p-4$ for odd primes $p$. The 4 December 2026 [Gram-matrix argument](gram_carry_rank.md) supersedes the older bounds in our paper. The Davis proof concerns proportional thresholds, not the small or square-root thresholds. Later work on the latter two is described below.

## Result

- **Gram bound** ([gram_carry_rank.md](gram_carry_rank.md), Theorem 4). Let $s$ be the largest integer of the parity of $k$ with $s<\ell$. If $s^2<k$, then $N(k,\ell)\le 4(k-1)+\lceil 2k(k-1)^2/(k-s^2)\rceil$. Consequences:
  - $N(k,c\sqrt k)\le 2(k-1)^2/(1-c^2)+4k-3$ for $0<c<1$;
  - $N(k,\sqrt k)\le 2k(k-1)^2+4(k-1)$;
  - $N(k,2)\le 2k^2+2k-4$ for odd $k$.
- **Paper** ([paper.pdf (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_0176/paper.pdf), now superseded by the Gram bound):
  - Theorem 1: $N(k,\ell)\le 7k^{5/2}$ for $k\ge20$ and $\ell\le1+\sqrt{k/20}$;
  - Theorem 2: $N(k,\ell)\le C_\delta k^{2+\delta}$ in the same range.
- **Linear threshold (historical).** Our earlier partial steps towards "is $N(k,ck)\le C^k$?" are in Sections 2–5 of the note. They build on a preprint of OpenAI on van der Waerden numbers, and were not a solution to the proportional question:
  - a balance result for progressions of low carry rank;
  - an obstruction to extending it;
  - an open sufficient condition for a negative answer.

The previous upper bound known to us on 4 December was $O(k^3)$ (see the last section).

## Proof sketch

**Gram bound.**

1. Fix $0\le i<j\le k-1$ and put $r=j-i$. To each $x\in[N]$ attach the rectangle $E_x=[\tfrac irx,\tfrac jrx]\times[\tfrac{k-1-j}r(N+1-x),\tfrac{k-1-i}r(N+1-x)]$.
2. For $x<y$ with $x\equiv y\pmod r$, the overlap $|E_x\cap E_y|$ equals $W(a,d)=a(N+1-a-(k-1)d)$, where $(a,d)$ is the progression with $x=a+id$ and $y=a+jd$. It is $0$ if that progression leaves $[N]$.
3. The integral of $(\sum_{x\equiv b}f(x)\mathbf 1_{E_x})^2$ is nonnegative. Summing over the classes $b$ and the pairs $(i,j)$ gives $\sum W S^2\ge kT-\binom k2\binom{N+2}3$, where $T=\sum W$.
4. Since $T/\binom{N+2}3\ge (N+3)/(4(k-1))-1$, some progression sum satisfies $S^2\ge k-2k(k-1)^2/(N+3-4(k-1))$.
5. Parity turns this into the threshold.

The weights vanish at both ends of $[N]$, so no boundary term appears. The paper's proof (below) instead fights the boundary with smooth cut-offs.

**Paper.** Let $f$ have $|\sum_P f|\le s$ on every $k$-progression in $[N]$ with difference $d\le D=2k-1$, and let $s^2\le k/20$.

1. **Lower bound.** For any finitely supported $g$, $\Phi(g)=\sum_{d\le D}\sum_{a\in\mathbb Z}|\sum_{i<k}g(a+id)|^2=\int|\hat g|^2\sum_{d\le D}F_k(d\theta)\ge\frac{4k^2}{\pi^2}\lVert g\rVert^2$. The inequality is Parseval together with Dirichlet's theorem: some $d\le D$ has $\lVert d\theta\rVert\le 1/(2k)$.
2. **The obstacle.** With $g=f\cdot 1_{[N]}$, the hypothesis bounds the progressions inside $[N]$ by $s^2DN\approx 0.1k^2N$. The progressions crossing the ends of $[N]$ contribute up to about $\frac43k^5$. This boundary term is what gives $O(k^3)$.
3. **Trapezoid (Theorem 1).** Take $g=\omega f$, where $\omega$ is a trapezoid with ramps of length $H$. On a progression, $\sum_i\omega(a+id)f(a+id)=\omega(t_0)\sum_if(a+id)+E$, where $t_0$ is the centre and $|E|\le dk^2/(4H)$. $E$ is nonzero only near the ramps, so the error is $O(k^7/H)$. Against $0.2k^2H$ this gives $H\approx k^{5/2}$.
4. **Smooth cut-offs (Theorem 2).** Use a $C^{r-1}$ cut-off, the distribution function of a sum of $r$ uniforms, and expand to order $r$ at $t_0$. The order-$j$ terms are the moments $\sum_i(i-c)^jf(a+id)$. By Fourier analysis (Lemmas 6–7 and Corollary 8 of the paper), their mean square is at most $2026\,k^{4j}$ times the mean square of the plain progression sums. The remainder is $O(k^{4r+3}/H^{2r-1})$.
5. **Bootstrap.** The moments are needed only near the ramps. Averaging over $U$ translates of the cut-off gains a factor $H/U$. They are then bounded through $\Phi(vf)$ for a wider cut-off $v$. A chain of $m$ nested cut-offs pushes the sharp boundary term $\frac43k^5$ down by $(k^4/X^2)^m$. With $r=m=\lceil1/(2\delta)\rceil$ and all scales $X\approx\lambda k^{2+\delta}$, every error term falls below the main term.

The exponent $2$ cannot be improved in general, because $N(p,2)\ge p^2-p+2$. The Gram bound reaches $O(k^2)$ directly.

## Files

- [gram_carry_rank.md](gram_carry_rank.md): the Gram bound with full proofs, and the partial results on the linear threshold.
- [paper.tex (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_0176/paper.tex), [paper.pdf (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_0176/paper.pdf): the earlier Fourier-analytic proof of $C_\delta k^{2+\delta}$, with explicit constants.

## Scripts

| Script | What it checks | Result |
|---|---|---|
| `fourier_lemmas.py [k…]` | Lemmas 5–7 and Corollary 8 numerically: $\min K\ge4k^2/\pi^2$, $\sum h\le820K$, the bound on $P_j$, and $\sum_d d^{2j}P_j\le2026k^{4j}K$ | all hold for k = 3, 5, 7, 11, 20, 31; for these k the observed constants stay below 13 (for 820) and 0.37 (for 2026). `--wrong` (D = k−1) breaks Lemma 5 |
| `cutoff_check.py [n]` | Lemma 9 (derivatives of the cut-off) and the Taylor remainder of Proposition 10, in exact rational arithmetic on random data | maximal ratios 1.0 and 0.5 (bound 1). `--wrong` (constant halved) fails |
| `thm52_constants.py [K]` | the arithmetic of the proof of Theorem 1, exactly, for 20 ≤ k ≤ K, and N ≤ 7k^{5/2} | holds for k ≤ 100000. `--wrong` (H = k^{5/2}/4) fails at k = 20 |
| `gram_carry_rank.py` | Proposition 1, Lemma 2 and Theorem 4 of `gram_carry_rank.md` in exact arithmetic (every $f$ for $N\le11$; the threshold arithmetic for $k\le2000$), and the carry construction of Proposition 8 | all hold. `--wrong` (negative term divided by 4; $q=2k$) fails |
| `small_values.py` | N(3,2) = 9 and N(5,2) = 22 by exhaustive search; the lower-bound colouring of [p(p−1)+1] for p ≤ 19 | as expected. `--wrong` (no flip) fails |

All scripts need only Python 3; `fourier_lemmas.py` also needs NumPy. These are numerical sanity checks. The lemmas are proved in the paper.

## Prior and independent work

- **Davis collection / OpenAI Codex (12 December 2026):** [overview](https://itsdavis.com/solved-conjectures/results/erdos-176-proportional/), [fixed-length proof](https://itsdavis.com/solved-conjectures/results/erdos-176-proportional/paired-scales/), and [bibliographic audit](https://github.com/1337isnot1337/solved-conjectures/issues/1498). The construction rules out every fixed proportional exponential bound; it does not determine the true growth or the bounds at the other thresholds.

- A. Adenwalla (forum, March 2026): parity gives $N(k,2)=N(k,1)$ for even $k$.
- **Z. Hunter** (forum, 1 April 2026) announced a simple argument giving $N(k,c\sqrt k)=O(k^3)$, with others, "to appear in a note". Steps 1–2 above are presumably that argument; we have not seen the note.
- **K. Kitamura** formalised in Lean $N(k,2)\le\lfloor 2(k^2-1)(k-1)(2k+1)/(k-3)\rfloor+1$ for $k\ge5$ ([repository](https://github.com/KitaKen1/erdos176-nk2-polynomial-bound-lean), 21 June 2026) and $N(k,\sqrt k)=O(k^5)$ ([repository](https://github.com/KitaKen1/erdos176-nksqrtk-polynomial-bound-lean), 23 June 2026). N. Sothanaphan screened the first and noted its relation to Hunter's argument.
- Exact values and the lower bound $N(p,2)\ge p(p-1)+2$: Goss ([Zenodo 21430486](https://zenodo.org/records/21430486), 18 July 2026, and the forum, 19 June 2026), T. A. Lystad ([Zenodo 21840279](https://zenodo.org/records/21840279), DRAT certificates through k = 15, and the forum, 10 August 2026), [Leo-Y-Zhang/DiscrepancyRecords](https://github.com/Leo-Y-Zhang/DiscrepancyRecords) ($N(17,2)=274$, not yet DRAT-checked) and [yotammanor/erdos-176-n19](https://github.com/yotammanor/erdos-176-n19) ($N(19,2)\ge344$). Sequence [A398541](https://oeis.org/A398541).
- The forum conjectured $N(k,2)\le k^2$ and $N(p,2)=p^2-p+2$ for primes $p\ge11$. The following later results address these conjectures.
- **Antigravity (Gemini 4 Neon) and GPT (gpt-6.3-astra), coordinated by Hua Tu (12 December 2026):** [Quadratic Bounds for Fixed-Length Arithmetic Progression Discrepancy, v1.0.0](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/tree/v1.0.0), reports $N(k,2)\le18k^2$, quadratic bounds at rational fractions of $\sqrt{k}$ (with the classical Matoušek–Spencer lower bound giving the real-valued order), and the stripe lower bound $N(2^m-1,2)\ge(2^m-1)^2$ for $m\ge2$.
- **Alejandro Perez-Valseca (21 December 2026):** [repository and proof](https://github.com/alejandroperezvalseca/erdos-176) (source revision [89494b0](https://github.com/alejandroperezvalseca/erdos-176/tree/89494b0a114a461e55065f3a0f78ae82cf49f370)) reports $N(k,2)\le k^2$ for every $k\ge2$, equality for Mersenne lengths $k=2^m-1$ and $N(p,2)/p^2\to1$ along primes. It explicitly credits the weighted second moment in our Gram note as an antecedent of its general bounds. Its universal square bound uses standard axioms for $k\ge148$, but the 62 remaining odd lengths use native computation and trust the Lean compiler. The exact endpoint and scope were checked in [CheckUniversal.lean](https://github.com/alejandroperezvalseca/erdos-176/blob/89494b0a114a461e55065f3a0f78ae82cf49f370/formal/CheckUniversal.lean); the entire external proof was not independently replayed here. An [independent reproduction report](https://www.erdosproblemaday.com/day/176-discrepancy-two-square-bound-lean-rebuilt) records rebuilding an earlier pinned revision; it is not peer review. The same repository reports standard-axiom proofs of $N(k,2)\le3^k$ for $k\ge2$ and $N(k,\sqrt{k})\le3^k$ for $k\ge1$.
- **Direct check of the stripe counterexample.** For $k=2^m-1$, put $L=k+1$ and colour $[k^2-1]$ periodically with $L/2$ plus signs followed by $L/2$ minus signs. Any allowed $k$-term progression has step $d<L$. A progression of $L$ terms in the infinite repetition has sum zero: its visited residues modulo $L$ pair with their translates by $L/2$, because $\gcd(d,L)$ divides $L/2$. Removing the last term leaves sum $\pm1$. Thus $N(k,2)\ge k^2$. At prime $k=31$, this gives $N(31,2)\ge961>932=31^2-31+2$, refuting the proposed prime formula. This elementary construction, credited above, was also checked for every progression in the five lengths $3,7,15,31,63$.
- Search on 3–4 December 2026 (erdosproblems page and forum, arXiv, Zenodo, GitHub): we found no upper bound below $O(k^3)$ other than the ones here. Zach Hunter is listed on the problem page as currently working on it.
- OpenAI, *Quantitative superexponential bounds for van der Waerden numbers* ([preprint](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026/paper.pdf), 23 September 2026), proves $W(k)>k^{10^{-5}k}$. Since $N(k,k)=W(k)$, an exponential bound fails at $c=1$. Sections 2–5 of the note use its construction.
