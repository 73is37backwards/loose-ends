# Three conjectures on independent divisibility pairs

**Source:** [Sullivan–Watling, Conjectures 6.5, 6.6 and 6.10 (2013)](https://math.colgate.edu/~integers/n65/n65.pdf).  
**Status:** All three refuted; checked in Lean.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

For the number $v(N)$ of independent divisibility pairs on $\{1,\ldots,N\}$, arbitrarily large $N$ have $v(N)>N/2$; arbitrarily large $N$ with $7\nmid N$ have $v(N)>0.45N$. The mean of $v(N)/N$ has an exact convergent-series limit strictly below $0.14387$. The companion extrema paper gives a universal divisor-weight asymptotic formula and exact limit superior and inferior, including the limit superior restricted to $7\nmid N$.

## Prior work

The original characterization and interval bounds are the starting point. The proof supplies exact finite certificates and the full limiting argument. A literature screen located no matching earlier result within this scope; priority is not guaranteed.

## Verification and files

[Paper](paper.pdf) · [Extrema paper](extrema.pdf) · [Lean](lean/) · [Technical notes and original checked sources](notes/) · [Checks](scripts/)
