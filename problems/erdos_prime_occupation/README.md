# Erdős: prime-factor occupation law

**Source:** [Erdős (1979), equation (4), p. 77](https://www.numdam.org/item/AST_1979__61__73_0.pdf).  
**Status:** Exact limiting distribution established. Lean derives it from three published estimates: Rosser–Schoenfeld on reciprocal primes, Auld–Neammanee on local probabilities and Ford’s Kubilius approximation; see the [verification record](verification.md).

## Statement and result

Order the distinct prime factors of $n$ as $p_1<\cdots<p_{\omega(n)}$ and count the indices $k$ with $k<\log\log p_k<k+1$. The count divided by $\sqrt{\log\log n}$ converges in natural distribution to the absolute value of a standard normal random variable. In particular its limiting distribution function is zero for negative thresholds and $2\Phi(t)-1$ for $t\ge0$, where $\Phi$ is the standard normal distribution function.

## Prior work

Erdős noted the correct scale in 1979 and asked to calculate the distribution. His 1969 arcsine result concerns a different, one-sided rank statistic. The nearby shrinking-window statements in the 1979 paper are also different. No earlier exact law for this width-one count was located; this is not a guarantee of priority.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_prime_occupation/paper.pdf) · [Lean](lean/) · [Verification](verification.md) · [Exact checks](scripts/check.py)
