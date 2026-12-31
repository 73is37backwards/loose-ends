# Erdős–Sárközy: sharp generalized-divisor bounds

**Source:** Erdős–Sárközy, Some asymptotic formulas on generalized divisor functions, [Part II (1982)](https://www.renyi.hu/~p_erdos/1982-30.pdf), Theorems 2 and 5; [Part III](https://www.impan.pl/shop/en/publication/transaction/download/product/103426), pp. 406–407; [Part IV](https://www.renyi.hu/~p_erdos/1980-40.pdf), Problems 1–2, p. 479; [1993 survey](https://bibliotekanauki.pl/articles/967357.pdf), Problems 10 and 12.\
**Status:** Proved; the sharp constants for Parts II and IV and the same-cutoff conjecture of Part III, whose stronger linear threshold is refuted.

## Statement and result

For $A\subseteq\mathbb N_{>0}$ let $H_A(x)=\sum_{a\in A,\ a\le x}1/a$ and $D_A(x)=\max_{1\le n\le x}\lvert\{a\in A:a\mid n\}\rvert$. How large must $D_A$ be when $H_A$ is large?

**Part II.** Among sets with $H_A(x)\to\infty$,
$$
\inf_A\limsup_{x\to\infty}\frac{\log D_A(x)}{(\log H_A(x))^2}=C_*=\frac{a^2e^2}{16(e^a-1)},
$$
where $a\in(1,2)$ is the unique root of $(2-a)e^a=2$; numerically $0.299<C_*<0.300$.

**Part IV, Problem 2.** Fix $\delta>0$. For every $b<1/4$ there is $R>1$ such that, for every integer $x\ge2$ and every $A$ with $H_A(x)>R$,
$$
\log D_A(x^{1+\delta})\ge b(\log H_A(x))^2.
$$
Every $b>1/4$ fails at all sufficiently large integers $x$, for finite sets of arbitrarily large reciprocal sum.

**Part IV, Problem 1.** Fix $\Omega,\varepsilon>0$. For all sufficiently large real $x$, $\log H_A(x)\ge(2\sqrt\Omega+\varepsilon)\sqrt{\log\log x}$ implies $D_A(x^2)>(\log x)^\Omega$. With $2\sqrt\Omega-\varepsilon$ instead, some finite set violates this at every sufficiently large integer $x$.

**Part III.** Let $L=\log\log x$. For all $a>2$ and $\omega>0$, all sufficiently large real $x$ and all $A$, $H_A(x)>L\exp(a\sqrt{\log L})$ implies $D_A(x)>\omega H_A(x)$. This is stronger than the conjectured threshold $L^{1+\varepsilon}$. The proposed linear threshold is false: for some $c,C>0$, at every sufficiently large integer $x$ a finite set has $H_A(x)\ge cL\log L$ and $D_A(x)\le CL\log L$.

The exact endpoints of these thresholds and the optimal same-cutoff threshold remain open.

## Prior work

Part II proved the lower and upper coefficients $e/16$ and $e/8$. Its Theorem 2 already resolves [Erdős #444](https://www.erdosproblems.com/444), so the constant found here is a sharpening, not a new solution of that problem. Part III proved its threshold with exponent 20, sketched $2+\varepsilon$ and conjectured $1+\varepsilon$; the proof here reuses its dyadic decomposition. [Part I](https://www.renyi.hu/~p_erdos/1983-26.pdf), Theorem 1′, and Part IV, Theorem 3, give sets with bounded $D_A/H_A$ and $H_A$ of order $L$; the sets here reach order $L\log L$. No earlier proof of these results was found.

## Verification and files

[Lean](lean/main.lean) checks every statement above with no external mathematical premise, including the [Mertens estimates (1874)](https://doi.org/10.1515/crll.1874.78.46) that the proof uses.
