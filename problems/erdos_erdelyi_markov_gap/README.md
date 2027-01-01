# Erdős's strict Markov gap for zero-free polynomials

**Source:** [Erdélyi, A Markov-type inequality for the derivatives of constrained polynomials (1990)](https://doi.org/10.1016/0021-9045(90)90124-9), §9, p. 334, a conjecture of Erdős.\
**Status:** Proved, also for complex coefficients.

## Statement and result

For every fixed $0<r<1$, there exist $0<c(r)<1$ and $N(r)$ such that every polynomial $p$ of degree at most $n\ge N(r)$ with no zero in the open disk $|z|<r$ satisfies

$$\max_{x\in[-1,1]}|p'(x)|\le c(r)n^2\max_{x\in[-1,1]}|p(x)|.$$

This is the conjecture as stated there, where the coefficients are real. The proof works for complex coefficients. Factorization at two small opposite imaginary points gives an exponential deficit for the polynomial lifted by the Joukowski map. The maximum-modulus principle transfers that deficit to a circle, so Cauchy's estimate makes the highest Chebyshev coefficients exponentially small. The remaining polynomial has degree strictly below $n$ by a fixed proportion; classical Markov gives the strict gap.

## Prior work

The source proves the order of the constrained Markov bound up to constants, and records as open whether the classical coefficient one can be improved for small $r$. Results for the full unit disk or disks near the endpoints do not imply this for an arbitrary small central disk. Halász's answer to the separate diamond question excludes zeros from a diamond whose corners include $\pm1$; excluding them from a central disk does not give that hypothesis. Searches on 1 January 2027 found no earlier equivalent.

## Verification and files

[Lean](lean/main.lean) checks the literal uniform supremum norm conclusion, including degrees below $n$. The only external premise is the classical complex-coefficient Markov inequality, stated for example in [Erdélyi–Szabados, p. 1](https://people.tamu.edu/~terdelyi/papers-online/er-sza.pdf). Factorization, the complex maximum-modulus and Cauchy estimates, and all new steps are formalized.
