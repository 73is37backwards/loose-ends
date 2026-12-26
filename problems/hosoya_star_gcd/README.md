# Generalized Hosoya stars of arbitrary length

**Source:** [Flórez–Higuita–Junes, 2014, Section 5, Open Questions 1–2 and Conjecture 13](https://cs.uwaterloo.ca/journals/JIS/VOL17/Florez/florez3.pdf).  
**Status:** Questions 1–2 answered; Conjecture 13 refuted.

## Statement and result

The generalized Hosoya triangle has entries $G_mG_n$ for a Fibonacci recurrence with arbitrary integer initial terms. For a star of length $s+1$, divide each of its two stride triples by its adjacent GCD ($g$ and $h$), writing their normalized terms as $X_0,X_1,X_2$ and $Y_0,Y_1,Y_2$.

The two triangle GCDs are exactly $gh\gcd(X_2,Y_2,L_s^2)$ and $gh\gcd(X_0,Y_0,L_s^2)$, where $L_s$ is the Lucas number. Their equality has a prime-by-prime characterization, and their common value is $gh\gcd(X_0,Y_0,L_s)$ whenever equal. No single positive modulus of the form proposed in Conjecture 13 works at any length. Even restricting its condition to endpoints does not repair it in general.

## Prior work

The length-two and length-three cases appear in the source. [Flórez–Higuita–Mukherjee (2018), Theorems 2–3 and Lemma 8](https://cs.uwaterloo.ca/journals/JIS/VOL21/Florez2/florez8.pdf) treats unit-step polynomial stars. A literature screen located no earlier solution of the unrestricted questions or refutation of Conjecture 13; priority is not guaranteed.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/hosoya_star_gcd/paper.pdf) · [Lean](lean/) · [Verification](verification.md)
