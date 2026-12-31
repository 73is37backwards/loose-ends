# Kovács: line-blocking sets in affine three-space

**Source:** [Kovács, *A superlinear improvement on line-free sets in Fₚ³*](https://arxiv.org/abs/2605.23437v2), §1 and Corollary 1.4 (2026).\
**Status:** Partial; a quadratic improvement on infinite prime subsequences.

## Statement and result

Let $a_2(3,q)$ be the minimum number of points meeting every affine line in three-dimensional space over a field with $q$ elements. The leading quadratic coefficient is open for prime orders. For every odd field order $q$ and every odd divisor $h$ of $q-1$, we construct a blocking set of size

$$3q^2-3q+1-\frac{h(q-1)}{2}.$$

In particular, for $q\equiv3\pmod{4}$, taking $h=(q-1)/2$ gives $a_2(3,q)\le(11q^2-10q+3)/4$, improving the leading coefficient from 3 to 2.75 for infinitely many primes. Its complement is line-free. The construction modifies plane sections using a multiplicative subgroup of odd order and a choice of one coset from each pair of opposite cosets. The coefficient $5/2$ [conjectured by Nagy's group](https://nagyzoli.web.elte.hu/RG.html) for all prime orders and the optimal bound remain open.

## Prior work

[Elsholtz et al. (2025)](https://arxiv.org/abs/2310.03382v2) obtained linear savings, including a residue-based construction. Kovács improves them to order $p^{3/2}$ using planar blocking layers and grids. [Donahue’s subsequent formalization](https://github.com/0thernes/erdos-142-superkovacs-ag3-pachpalincza-z6-and-krachun-lift) claims an unbounded improvement factor over $p^{3/2}$ for all primes. For square field orders the same work gives a better construction from Baer subplanes, with leading coefficient 2; the gain here concerns the other orders, above all primes. The layer method saves a positive fraction of $p^2$ on the stated subsequences. No equivalent earlier construction was found (searches of 31 December 2026).

## Verification and files

[Lean](lean/main.lean) checks the general construction, exact cardinality, all affine lines, complementary line-free sets and the prime-field specialization, without external mathematical premises.
