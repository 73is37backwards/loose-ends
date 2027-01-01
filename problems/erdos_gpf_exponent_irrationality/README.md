# Erdős: irrationality of the shifted greatest-prime-factor series

**Source:** [Erdős, *On the irrationality of certain series* (1957), p. 212](https://users.renyi.hu/~p_erdos/1957-07.pdf#page=1), last question.\
**Status:** Proved for every integer base.

## Statement and result

Let $P(n)$ be the greatest prime factor of $n>1$, with $P(1)=1$. Erdős's question has an affirmative answer:

$$\sum_{n\ge1}t^{-(n+P(n))}\notin\mathbb Q\qquad(t\in\mathbb Z,\ t\ge2).$$

Changing the convention at $1$ changes only a rational term. The shifted totient question is not addressed.

Let $a_k$ count the inputs with $n+P(n)=k$. In every fixed residue class, their mean is one and their support has lower density at least $751/1000$. A positive lower density of exponents have at least two preimages. If the series were rational, its scaled tails would have eventually periodic fractional parts and mean $1/(t-1)$ in every progression. The carry recurrence and the support bound force $a_k=1$ on a density-one set, a contradiction.

## Prior work

Erdős's 1957 methods settle related unshifted series; this is the shifted exponent, not a series with greatest-prime-factor coefficients. The [joint Dickman law (2026), Theorem 1.1](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/paper.pdf) supplies the simultaneous prime-factor distribution, not irrationality. No equivalent prior solution was found in the priority search.

## Verification and files

[Lean](lean/main.lean) checks the literal series, all new counting, analytic and carry arguments, with explicit published prime estimates ([Rosser–Schoenfeld 1962, pp. 69–70](https://doi.org/10.1215/ijm/1255631807)) and the stated joint and marginal Dickman laws and standard Dickman values. The premises are displayed in [PrimeEstimates.lean](lean/PrimeEstimates.lean) and [Doubles.lean](lean/Doubles.lean).
