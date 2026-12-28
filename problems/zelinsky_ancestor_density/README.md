# Zelinsky (2002), Conjecture 35: descendant densities

**Source:** J. Zelinsky, [Tau Numbers: A Partial Proof of a Conjecture and Other Results](https://cs.uwaterloo.ca/journals/JIS/VOL5/Zelinsky/zelinsky9.pdf), Journal of Integer Sequences 5 (2002), Article 02.2.8, p. 10.\
**Status:** Proved. Lean verifies the new argument from two explicitly stated classical estimates.

## Statement and result

If $T(X)$ counts positive integers $n\le X$ with $\tau(n)\mid n$, and $T_k(X)$ counts those with a given ancestor $k$ in Zelinsky's generation relation, then $T_k(X)/T(X)\to0$ for every fixed $k$. More strongly, the number having any odd ancestor is $O(X(\log X)^{-1/2}(\log\log X)^{-9/8})$.

## Prior work

Zelinsky described the even-ancestor case as straightforward; we include it for completeness. The new part handles all odd ancestors simultaneously. The generator criterion is known from [Abel–Lauer–Redi (2021), Theorem 4](https://doi.org/10.12697/ACUTM.2021.25.07) and is credited in the proof.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/zelinsky_ancestor_density/paper.pdf) · [Lean sources](lean/) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/zelinsky_ancestor_density/verification.md)

The Lean theorem conjecture35_HR_Spiro assumes only the uniform [Hardy–Ramanujan count](https://ramanujan.sirinudi.org/Volumes/published/ram35.html) (1917, Lemma A) and the eventual lower bound implied by [Spiro's asymptotic](https://doi.org/10.1016/0022-314X(85)90012-5) (1985, Theorem 1). Neither external theorem is formalised here; no descendant-count estimate is assumed.
