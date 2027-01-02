# O’Neill–Spiro Question 1: opposite density gaps for two shared-chord patterns

**Source:** [O’Neill–Spiro, Question 1](https://arxiv.org/html/2109.09931#S4).\
**Status:** Refuted. Both proposed asymptotics ruled out; checked in Lean.

## Statement and result

For two triangles sharing a chord, the opposite-side pattern needs more than $(1/6+10^{-12})n^2$ triangles in every saturated family for $n\ge10^{12}$. For the same-side pattern there are saturated families with at most $(29/180)n^2$ triangles at every positive multiple of 30. Neither minimum is asymptotic to $n^2/6$.

## Prior work

The source poses both questions. With $\mathrm{sat}(n,D_i)$ the least number of triangles in a saturated family, it proves, up to $O(n)$, $n^2/6\le\mathrm{sat}(n,D_1)\le n^2/4$ for the opposite-side pattern $D_1$ ([Proposition 4.7](https://arxiv.org/html/2109.09931#S4)) and $n^2/12\le\mathrm{sat}(n,D_2)\le5n^2/24$ for the same-side pattern $D_2$ (Proposition 4.8). These bounds leave the proposed constant possible for both patterns; the bounds above exclude it but do not determine exact constants.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/oneill_spiro_diagonal/paper.pdf) · [Lean](lean/)
