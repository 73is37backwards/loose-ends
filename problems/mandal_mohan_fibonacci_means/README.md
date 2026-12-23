# Integral means along Fibonacci progressions

**Source:** [Mandal–Mohan, Remark 1.6](https://arxiv.org/abs/2611.32519v1).  
**Status:** Partial; two infinite families proved.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

For every positive stride and power at zero offset, there are infinitely many odd integral signed means $\frac1n\sum_{i\le n}s^iF_{di}^k$ with a favorable sign $s=\pm1$: either sign when $k$ is odd, and $s(-1)^{dk/2}=-1$ when $k$ is even. For even strides $d\ge4$, $d\ne6$, every offset and positive power admits infinitely many odd lengths with an integral mean. Arbitrary offsets for odd strides, and strides 2 and 6, remain unresolved.

## Prior work

The manuscripts credit the original near-identity lifting lemmas and prior Fibonacci congruences. For powers 1, 2 and 3 the source already settles the strides divisible by four, so for those powers the new even strides are $d\equiv2\pmod4$, $d\ge10$. The two LeanClassics files are retained under their upstream Apache-2.0 licence; see the technical notes for the exact upstream revision. A literature screen located no matching earlier result within this scope; priority is not guaranteed.

## Verification and files

Lean checks the zero-offset theorem, the finiteness of the exceptional primes behind it, and the even-stride theorem for every offset. The Python programs are finite checks only.

[Paper](paper.pdf) · [Even-stride paper](even-strides-paper.pdf) · [Lean](lean/) · [Technical notes and original checked sources](notes/) · [Checks](scripts/)
