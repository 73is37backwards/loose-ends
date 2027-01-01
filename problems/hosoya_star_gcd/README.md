# Generalized Hosoya stars of arbitrary length

**Source:** [Flórez–Higuita–Junes, 2014, Section 5, Open Questions 1–2 and Conjecture 13](https://cs.uwaterloo.ca/journals/JIS/VOL17/Florez/florez3.pdf).\
**Status:** Refuted; Questions 1–2 answered. Zixuan He previously settled Question 2 and refuted Conjecture 13.

## Statement and result

The generalized Hosoya triangle has entries $G_mG_n$ for a Fibonacci recurrence with arbitrary integer initial terms. Write $G_i$ for the terms of the recurrence, with $G_1,G_2$ not both zero. A star of length $s+1$ ($s\ge1$, $m\ge1$, $n\ge2s+1$) has stride triples $x_i=G_{m+is}$ and, in the opposite direction, $y_i=G_{n-is}$, for $i=0,1,2$. Put $g=\gcd(x_0,x_1)$, $h=\gcd(y_0,y_1)$, $X_i=x_i/g$ and $Y_i=y_i/h$.

The two triangle GCDs are exactly $gh\gcd(X_2,Y_2,L_s^2)$ and $gh\gcd(X_0,Y_0,L_s^2)$, where $L_s$ is the Lucas number. Their equality has a prime-by-prime characterization, and their common value is $gh\gcd(X_0,Y_0,L_s)$ whenever equal. No single positive modulus of the form proposed in Conjecture 13 works at any length. Even restricting its condition to endpoints does not repair it in general.

## Prior work

The length-two and length-three cases appear in the source. [Flórez–Higuita–Mukherjee (2018), Theorems 2–3 and Lemma 8](https://cs.uwaterloo.ca/journals/JIS/VOL21/Florez2/florez8.pdf) treats unit-step polynomial stars. [He (30 November 2026)](https://worldresearchstate.com/research/papers/WRS-P000652/v/1/) computed the common divisor of the six vertices at every length, which answers Question 2, and refuted Conjecture 13 with two stars of length four. The contributions here are the separate formulas for the two triangles, the characterization of when they agree (Question 1), the failure of the conjecture at every length, and the classification of the endpoint-only variant. After the [22 December commit here](https://github.com/73is37backwards/loose-ends/commit/68b5c6e5ea8706dd9f312b96f7b6461f4663e314), [a later proof](https://github.com/alexlegeartis/MathNotSlop/blob/1dd9863ac772f367fd638291b25d879732f7458b/results/number-theory/generalized-hosoya-star-gcds/proof.md) (26 December) also gave an all-length equality criterion and the common value, and ruled out every positive modulus at length four.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/hosoya_star_gcd/paper.pdf) · [Lean](lean/) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/hosoya_star_gcd/verification.md)
