# Erdős (1957): irrationality of a shifted divisor-sum series

**Source:** [Erdős, *On the irrationality of certain series* (1957), p. 212](https://users.renyi.hu/~p_erdos/1957-07.pdf#page=1), the second of the final three series.\
**Status:** Proved for every integer base greater than one.

## Statement and result

Write $\sigma(n)=\sum_{d\mid n}d$. Erdős asks whether

$$\sum_{n=1}^{\infty}\frac{1}{t^{n+\sigma(n)}}$$

is irrational for every integer $t>1$. The answer is yes.

Group the terms by their exponents, retaining multiplicities. Rationality would force each positive normalized tail to be at least the reciprocal of a fixed denominator. For any prescribed finite number of shifts, disjoint prime sets and the Chinese remainder theorem give an arithmetic progression on which the average multiplicities at those shifts are arbitrarily small. The remaining geometric tail is controlled by a linear bound. This contradicts the rational lower bound. The two neighboring shifted series are not addressed.

## Prior work

The original paper proves the unshifted $\sigma(n)$ exponent case. [Pollack–Pomerance (2013), Lemma 5 and Remark, pp. 5–6](https://www.pollack-math.net/erdossurvey.pdf#page=5) give the density-one divisibility of $\sigma(n)$ by any fixed modulus; [Erdős (1973), Satz II](https://users.renyi.hu/~p_erdos/1973-27.pdf#page=3) uses related residue counts for $\sigma(n)-n$. [Kaneko–Suzuki–Tachiya (2026), Corollary 3](https://arxiv.org/abs/2601.20743) handles nonnegative integer weights on the unshifted exponents, not the extra factor $t^{-n}$. No equivalent earlier solution was found in the priority search.

## Verification and files

[Lean](lean/main.lean) proves the literal irrationality statement with one explicit published premise: the fixed-modulus density-one divisibility just cited. The divisor-sum growth, CRT, multiplicity counts, summable-tail estimates and rationality contradiction are formalized.
