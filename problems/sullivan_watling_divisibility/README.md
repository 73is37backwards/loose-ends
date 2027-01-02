# Three conjectures on independent divisibility pairs

**Source:** [Sullivan–Watling, Conjectures 6.5, 6.6 and 6.10 (2013)](https://math.colgate.edu/~integers/n65/n65.pdf).\
**Status:** Refuted; all three conjectures, checked in Lean. Chen previously refuted Conjectures 6.5 and 6.6.

## Statement and result

For the number $v(N)$ of independent divisibility pairs on $\lbrace 1,\ldots,N\rbrace$, arbitrarily large $N$ have $v(N)>N/2$; arbitrarily large $N$ with $7\nmid N$ have $v(N)>0.45N$. The mean of $v(N)/N$ has an exact convergent-series limit strictly below $0.14387$. The companion extrema paper gives a universal divisor-weight asymptotic formula and exact limit superior and inferior, including the limit superior restricted to $7\nmid N$.

## Prior work

The original characterization and interval bounds are the starting point. The proof supplies exact finite certificates and the full limiting argument. [Gerald Chen (15 December 2026)](https://doi.org/10.5281/zenodo.25218626) refuted Conjectures 6.5 and 6.6 with explicit numbers a week before this page. The contributions here are the refutation of Conjecture 6.10, the exact limit of the mean and the exact limit superior and inferior.

## Verification and files

For Conjecture 6.6, Lean checks the stronger statement in the paper: arbitrarily large $N$ with $7\nmid N$ satisfy $v(N)>0.45N$ (`infinite66_seven`). The original $420\nmid N$ theorem `infinite66` follows.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/sullivan_watling_divisibility/paper.pdf) · [Extrema paper (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/sullivan_watling_divisibility/extrema.pdf) · [Lean](lean/) · [Archived technical notes and original checked sources](https://github.com/73is37backwards/loose-ends/tree/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/sullivan_watling_divisibility/notes) · [Checks](scripts/)
