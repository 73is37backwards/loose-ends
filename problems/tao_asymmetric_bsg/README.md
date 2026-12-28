# Asymmetric Balog–Szemerédi problem

**Source:** [Croot–Lev (2007), Problem 4.9](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=16), contributed by Terence Tao.  
**Status:** Refuted.

## Statement and result

For finite integer sets $A,B$ with $|A|=m\ge n=|B|>0$, and $G\subseteq A\times B$, the question asks whether a restricted sumset of size less than $Km$ on at least $\delta mn$ pairs forces subsets of fixed positive relative sizes whose ordinary sumset has size at most $Cm$.

The answer is negative for every $0<\delta<1$ and $K>1$. The digit-box construction makes the restricted sums a subset of $A$, but for arbitrary $c,C>0$ every $A'\subseteq A$, $B'\subseteq B$ with $|A'|\ge cm$, $|B'|\ge cn$ has $|A'+B'|>Cm$. The density-one case is immediate, so the restriction on $\delta$ is sharp.

## Prior work

The closest earlier material is Ruzsa's example in Tao–Vu, [*Additive Combinatorics*](https://doi.org/10.1017/CBO9780511755149) (2006), Exercises 2.6.1 and 2.6.2, about unrestricted sumsets and difference sets. The [Archived verification record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/tao_asymmetric_bsg/verification.md#priority-screen) compares the two.

## Verification and files

The full counterexample, including the integer encoding, graph density, exact second moment, and arbitrary real constants, is verified in Lean 4.36. The proof does not assume a structural theorem.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/tao_asymmetric_bsg/paper.pdf) · [Lean](lean/Main.lean) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/tao_asymmetric_bsg/verification.md) · [Checker](scripts/check.py)
