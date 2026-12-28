# Kiss's questions on local reflexivity of bisymmetric operations

**Source:** G. Kiss, *On noncontinuous bisymmetric strictly monotone operations*, [arXiv:2601.16247v3](https://arxiv.org/abs/2601.16247v3) (2026), Questions 6.4, 6.5 and 6.6.\
**Status:** Refuted. Questions 6.4 and 6.5 have a positive answer if and only if the interval is compact. In Question 6.6, one interior reflexive point does not force continuity at that point or on any open set.

## Statement and result

Let $I$ be a real interval with more than one point, and let $F:I^2\to I$ be symmetric, strictly increasing in each variable, and bisymmetric: $F(F(x,y),F(u,v))=F(F(x,u),F(y,v))$. Continuity is not assumed. A point $x$ is reflexive if $F(x,x)=x$.

- **Question 6.4.** If $F$ has two distinct reflexive points, must $F$ be continuous on $I^2$? Yes if $I$ is compact. No for every other interval.
- **Question 6.5.** If $F$ is reflexive on a nondegenerate subinterval, must it be reflexive on $I$? Yes if $I$ is compact. No for every other interval. On $\mathbb R$ and on $[0,\infty)$ a counterexample to both questions is $F(x,y)=\lfloor x\rfloor+\lfloor y\rfloor+\frac{\lbrace x\rbrace+\lbrace y\rbrace}2$.
- **Question 6.6.** There is an associative $F$ on $\mathbb R$ with these properties whose only reflexive point is $0$, and such that $x\mapsto F(x,y)$ is discontinuous on a dense set for every $y\notin\mathbb Z$. So $F$ is not continuous on any nonempty open subset of $\mathbb R^2$. It is also not continuous at $(0,0)$. It adds the digits of numbers written in different bases.

Questions 6.1 and 6.2 of the source, which ask for a description of all such operations without continuity, remain open.

## Prior work

- Kiss (Theorem 5.1 of the source) proved that reflexive points $a<b$ give reflexivity and continuity on $[a,b]^2$. His example with a single reflexive point (Remark 3.9) has it at an endpoint.
- Burai, Kiss and Szokol ([Acta Math. Hungar. 165 (2021)](https://doi.org/10.1007/s10474-021-01185-z)) proved continuity when every point is reflexive.
- Kiss and Okamura ([arXiv:2611.23300](https://arxiv.org/abs/2611.23300)) removed symmetry from that theorem and so answered Question 6.3 of the source. They do not treat Questions 6.4–6.6.

## Verification and files

Lean proves the answers to the three questions and the stated properties of both examples, with no external premise. It does not include Aczél's theorem, by which the operations in the compact case are quasi-arithmetic means.

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/kiss_bisymmetric_reflexivity/paper.pdf)
- [Lean development](lean/Main.lean) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/kiss_bisymmetric_reflexivity/verification.md) · [Exact checks](scripts/check.py)
