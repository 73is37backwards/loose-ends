# Divisibility of consecutive products

**Source:** [Erdős–Straus (1977), p. 64](https://users.renyi.hu/~p_erdos/1977-18.pdf#page=2).\
**Status:** Proved for the fixed-order upper-bound question.

## Statement and result

For positive integers $n,k$, put $A(n,k)=\prod_{i=1}^{k}(n+i)=(n+k)!/n!$ and let $f(n,k)$ be the least $m>n$ with $A(n,k)\mid A(m,k)$. Erdős and Straus asked whether, for $k>5$, some $\delta>0$ gives $f(n,k)<n^{k-\delta}$ for all sufficiently large $n$. We prove

$$f(n,k)\le (k-1)(n+k)^{k-1}\qquad(k\ge6,\ n\ge2(k-1)!+k).$$

Thus $f(n,k)=O_k(n^{k-1})$ and the original question holds with $\delta=1/2$ for every fixed $k\ge6$. Removing a maximum-valuation slot for each prime below $k$ bounds the product of the remaining small-prime parts by $(k-1)!$. A distinct-product comparison gives a slot whose small-prime part is below $k$. The complementary factor then determines a congruence for a consecutive block containing an explicit endpoint. The lower-bound questions in the same paragraph are not claimed here.

## Prior work

The valuation argument is related to [Erdős–Selfridge (1975), Lemma 2, pp. 294–295](https://users.renyi.hu/~p_erdos/1975-46.pdf#page=3). [Erdős (1981), p. 15](https://users.renyi.hu/~p_erdos/1981-09.pdf#page=13) records a uniform $O(k)$ bound for the minimum small-prime part; his stronger $o(k)$ conjecture is not settled here. Recent variable-length binomial-divisibility results have different quantifiers. [Zhang (2026), Lemma 2.4, proof](https://ryzfsu.github.io/papers/equal-radicals-consecutive-products.pdf#page=5) already implies the separate almost-all lower-bound direction by counting fixed quotients. No equivalent earlier upper bound was found.

## Verification and files

[Lean](lean/main.lean) checks the literal minimum, construction, finite comparisons for $6\le k<2048$, large-order estimate, and the original strict exponent bound. The sole explicit published premise is [Rosser–Schoenfeld (1962), Theorem 1, (3.2), p. 69](https://doi.org/10.1215/ijm/1255631807).
