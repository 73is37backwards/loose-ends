# The Komornik–Loreti conjecture

**Source:** V. Komornik, P. Loreti, *A Bernstein type inequality*, [arXiv:1003.1278](https://arxiv.org/abs/1003.1278) (2010), Conjecture 2.1.\
**Status:** Proved for every $M$; checked in Lean.

## Statement and result

Let $H(x)=\cos x$ for $|x|\le\pi/2$ and $H(x)=0$ otherwise. Let $M\ge1$ be an integer and $(\lambda_n)$ a strictly increasing sequence with $\lambda_{n+M}-\lambda_n\ge\pi$ for all $n$. The conjecture states that every finite real sum $G(x)=\sum a_nH^M(x+\lambda_n)$ satisfies

$$\int_{\mathbb R}|G'|^2\le M^2\int_{\mathbb R}|G|^2 .$$

We prove:

- The conjecture, for every $M$. The authors proved it for $M=1$ and $M=2$.
- Total positivity (all minors nonnegative). Let $p$ be a nonnegative integer. If every open interval of length $\pi$ contains at most $p+2$ points $l_j$, then $\det(\cos_+^\alpha(x_i-l_j))\ge0$ for all increasing $x_i,l_j$ and all orders, for real $\alpha>p$ and for $\alpha=p$. Here $\cos_+^\alpha$ is $\cos^\alpha$ on $(-\pi/2,\pi/2)$ and zero elsewhere.
The historical written proof also establishes optimality of the constant and gap condition; these are not part of the formal result.

## Prior work

- The source reduces the conjecture for $M\ge2$ to the positivity of a quadratic form (Lemma 4.1) and proves it for $M=2$.
- Without a gap condition, for $\alpha\ge0$ and $r\ge2$, determinants of $\cos_+^\alpha(x_i-l_j)$ of order at most $r$ are all nonnegative exactly when $\alpha\ge r-2$. This is essentially due to Schoenberg (1955); see Khare ([arXiv:2008.05121](https://arxiv.org/abs/2008.05121)). The result here removes the restriction on the order under a gap condition.

## Verification and files

Lean proves the conjecture as stated, and the total positivity theorem, with no external premise. The two optimality statements are proved only in the archived paper.

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/komornik_loreti_bernstein/paper.pdf)
- [Lean development](lean/Main.lean) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/komornik_loreti_bernstein/verification.md) · [Numerical checks](scripts/check.py)
