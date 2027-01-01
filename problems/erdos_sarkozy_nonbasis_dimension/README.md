# Hausdorff dimension of asymptotic nonbases

**Source:** [Erdős–Sárközy (1978), Problem 4, pp. 410–411](https://dmlcz-proxy.ics.muni.cz/handle/10338.dmlcz/128760); first posed in [Sárközy (1977), pp. 112 and 123](https://annalesm.elte.hu/annales20-1977/Annales_1977_T-XX.pdf).\
**Status:** Already known (Ding–Liu, 17 December 2026); proved again here, by another method, for every order $k\ge3$.

## Statement and result

An infinite subset $A\subseteq\mathbb N_0$ is an asymptotic basis of order $k$ if every sufficiently large integer is a sum of exactly $k$ members of $A$, with repetitions permitted. Let $\Gamma_k$ contain the infinite sets that are not such bases and put $\rho(A)=\sum_{a\in A}2^{-(a+1)}$.

$$\dim_H\rho(\Gamma_k)=\frac12\qquad(k\ge3).$$

This answers the question for every order it left open; order two has dimension $\log3/\log4$ (Sárközy, 1977). For a missing sum $n$, either a short binary prefix is sparse, or a small subset of that prefix defines a graph whose independent sets contain the possible longer prefixes. A deterministic greedy fingerprint leaves at most $(\frac12+o(1))n$ free digits. The resulting dyadic covers have summable costs in every dimension above one half. Infinite subsets of the even integers give the matching lower bound.

## Prior work

[Ding and Liu (17 December 2026)](https://github.com/Latmaton/Erdos-Sarkozy-1978-problem-4), Theorem 1.1, proved the same equality first. Their theorem is more general: it allows $o(n^{k-1})$ representations along a subsequence, and has a quantitative form. They use a bound of Kahn for independent sets; the proof here uses a greedy fingerprint.

Sárközy (1977), Theorems 2–3, established the lower bound, convergence of the dimensions to one half as the order tends to infinity, and the dimension of the intersection of all nonbasis classes. He left the exact dimension for each fixed $k\ge3$ open. The [1996 paper of Nathanson–Sárközy](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1996-87.pdf) studies minimal bases and maximal nonbases, and records the earlier limiting result. The compression step uses the classical [Kleitman–Winston method (1982)](https://doi.org/10.1016/0012-365X(82)90204-7); Alon’s sum-free counting argument, as presented in [Samotij (2015), §3.2](https://math.tau.ac.il/~samotij/papers/KW-survey.pdf), is a close methodological precedent.

## Verification and files

[Lean](lean/main.lean) formalizes the literal binary encoding, the deterministic graph compression and prefix covers, upper Hausdorff bound, matching dimension lower bound, and the extension from order three to all higher orders. No external mathematical premises are needed.
