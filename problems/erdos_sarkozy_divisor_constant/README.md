# Erdős–Sárközy: sharp generalized-divisor bounds

**Source:** [Erdős–Sárközy, Some asymptotic formulas on generalized divisor functions, II (1982)](https://www.renyi.hu/~p_erdos/1982-30.pdf), Theorems 2 and 5, pp. 117 and 134; [Part IV](https://www.renyi.hu/~p_erdos/1980-40.pdf), Problems 1–2, p. 479; [1993 survey](https://bibliotekanauki.pl/articles/967357.pdf), Problem 12, p. 208.\
**Status:** Proved; sharp limsup and uniform pointwise coefficients; both Part IV questions at the sharp first-order scale.

## Statement and result

For $A\subseteq\mathbb N_{>0}$ let $H_A(x)=\sum_{a\in A,\ a\le x}1/a$ and $D_A(x)=\max_{1\le n\le x}\lvert\{a\in A:a\mid n\}\rvert$. If $H_A(x)\to\infty$, the optimal universal coefficient is
$$
\inf_A\limsup_{x\to\infty}\frac{\log D_A(x)}{(\log H_A(x))^2}=C_*=\frac{a^2e^2}{16(e^a-1)},
$$
where $a\in(1,2)$ is the unique root of $(2-a)e^a=2$. In particular $0.299<C_*<0.300$.

For every $c<C_*$ and every such $A$, $\limsup D_A(x)e^{-c(\log H_A(x))^2}=\infty$. For every $c>C_*$ there exists such an $A$ for which that expression tends to zero. No assertion is made at the exact endpoint.

For every fixed $\delta>0$ the optimal uniform pointwise coefficient is $1/4$: for every $b<1/4$ there is $R>1$ such that, for every integer $x\ge2$ and every finite or infinite $A$, $H_A(x)>R$ implies
$$
\log D_A(x^{1+\delta})\ge b(\log H_A(x))^2.
$$
Every $b>1/4$ fails for finite sets at all sufficiently large integer cutoffs, even with arbitrarily large reciprocal mass. This answers Part IV, Problem 2 (also 1993 Problem 12). For Part IV, Problem 1 and fixed $\Omega>0$, the threshold for $D_A(x^2)>(\log x)^\Omega$ has sharp first-order constant $2\sqrt\Omega$ in $\log H_A(x)/\sqrt{\log\log x}$: above it by any fixed positive margin suffices for all sufficiently large real $x$; below it by any fixed positive margin fails at every sufficiently large integer $x$. Neither exact boundary is asserted.

## Prior work

The 1982 paper gives lower and upper coefficients $e/16$ and $e/8$, respectively. Its Theorem 2 already resolves [Erdős #444](https://www.erdosproblems.com/444), which asks only for domination of every fixed power of the reciprocal sum. Here a random divisor amplifier supplies the matching universal lower bound, and an exponential tilt of the prime-factor profile sharpens the earlier construction. This is a sharp strengthening, not a new solution of #444. The pointwise result uses LCM-conditioned amplification and a second prime-factor profile; Part IV and the 1993 survey pose the smaller-dilation problem explicitly. No matching earlier sharp theorem was found; priority remains provisional.

## Verification and files

[Lean](lean/main.lean) checks both inequalities, uniqueness of the constant, the real-parameter formulation, its certified numerical interval, both pointwise inequalities and the original real-cutoff questions. There are no external mathematical premises. The proof also derives the classical [Mertens estimates (1874)](https://doi.org/10.1515/crll.1874.78.46) in Lean: $\sum_{p\le x}(\log p)/p=O(\log x)$ and $\sum_{p\le x}1/p=\log\log x+O(1)$. The probabilistic construction and partial summation are proved in Lean.
