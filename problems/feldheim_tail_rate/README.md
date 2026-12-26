# The growth rate forced by the Feldheim–Feldheim theorem

**Source:** S. Steinerberger, *A sharp estimate for probability distributions* (2019), [§1.3](https://arxiv.org/abs/1801.00663), and *Some open problems* (version of 6 January 2025), [Problem 27, pp. 29–30](https://web.archive.org/web/20250520163530/https://faculty.washington.edu/steinerb/openproblems.pdf).

**Status:** The two proposed constants were refuted, and the existence of smaller ones proved, by [OpenAI Codex and Davis (November 2026)](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/steinerberger-feldheim-tail). The growth rate at arbitrarily large thresholds is determined here for all laws of finite mean. The best constants in the single-threshold bounds remain open.

## Statement and result

Let $X,Y\ge0$ be independent with the same law of unbounded support, and

$$R(z)=\frac{\mathbb P(X+Y\ge2z,\ \min(X,Y)\le z)}{\mathbb P(X+Y\ge2z,\ \min(X,Y)\ge z)}.$$

Feldheim and Feldheim proved $\limsup R(z)=\infty$. Steinerberger asked how fast $R$ must grow, with a linear rate as the first guess. Let $\varphi>0$ be nondecreasing with $\varphi(z)=o(z)$.

- **Finite mean.** Some law of finite mean has $R=O(\varphi)$ if and only if $\int_1^\infty\varphi(z)^{-2}dz<\infty$. So $R(z)/\sqrt{z\log z}$ is always unbounded, while $R(z)\le\sqrt z(\log z)^\beta$ is possible for every $\beta>1/2$.
- **A single law, any mean.** If the integral diverges and $\varphi(2z)=O(\varphi(z))$, then $R=O(\varphi)$ if and only if $1/\mathbb P(X\ge z)=O(\varphi)$.

Atoms are allowed. Without a condition on the mean, $R$ can grow arbitrarily slowly.

## Prior work

- [Feldheim–Feldheim (2021)](https://arxiv.org/abs/1609.03004) prove the qualitative theorem, also for two different laws.
- [OpenAI Codex and Davis (2026)](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/steinerberger-feldheim-tail/CONVEX-HAZARD-RATE.md) prove, for doubling $\varphi$, that a convergent integral suffices, and that it is necessary for nonatomic laws with convex $-\log\mathbb P(X>z)$. New here are the necessity for every law of finite mean, without convexity, nonatomicity or doubling, and the criterion for a single law. For sufficiency, a different law gives $R\le\varphi$ instead of $R=O(\varphi)$.

## Verification and files

Lean proves both statements for the literal ratio, with no external premise. The examples of rates and the remark on slow growth are proved only in the archived paper.

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/feldheim_tail_rate/paper.pdf)
- [Lean development](lean/Main.lean) · [Verification](verification.md) · [Numerical checks](scripts/check.py)
