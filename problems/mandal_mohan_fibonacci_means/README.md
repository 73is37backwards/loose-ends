# Integral means along Fibonacci progressions

**Source:** [Mandal–Mohan, Remark 1.6](https://arxiv.org/abs/2611.32519v1).  
**Status:** Partial; two infinite families proved.

## Statement and result

For every positive stride and power at zero offset, there are infinitely many odd lengths $n$ for which the signed mean $\frac1n\sum_{i\le n}s^iF_{di}^k$ is an integer, with a favorable sign $s=\pm1$: either sign when $k$ is odd, and $s(-1)^{dk/2}=-1$ when $k$ is even. For even strides $d\ge4$, $d\ne6$, every offset and positive power admits infinitely many odd lengths with an integral mean. This does not settle arbitrary offsets for odd strides or for strides 2 and 6. At stride 6, [the follow-up on stride six](https://github.com/the-omega-institute/trureturing/issues/40982#issuecomment-7465164420) gives a written first-power construction at every even offset and several classes of odd offsets.

## Prior work

The archived papers credit the original near-identity lifting lemmas and prior Fibonacci congruences. For powers 1, 2 and 3 the source already settles the strides divisible by four, so for those powers the new even strides are $d\equiv2\pmod4$, $d\ge10$. The two LeanClassics files are retained under their upstream Apache-2.0 licence; see the technical notes for the exact upstream revision. For the first power, [TrureTuring #40982](https://github.com/the-omega-institute/trureturing/issues/40982) (6 December 2026) already treats the positive sign at zero offset for every stride in Remark 1.6 ($d\ge5$, $4\nmid d$), and all offsets for the even strides $d\ge10$ with $4\nmid d$. The contribution here is the extension to every positive power and to signed means.

## Verification and files

Lean checks the zero-offset theorem, the finiteness of the exceptional primes behind it, and the even-stride theorem for every offset. The Python programs are finite checks only.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/mandal_mohan_fibonacci_means/paper.pdf) · [Even-stride paper (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/mandal_mohan_fibonacci_means/even-strides-paper.pdf) · [Lean](lean/) · [Archived technical notes and original checked sources](https://github.com/73is37backwards/loose-ends/tree/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/mandal_mohan_fibonacci_means/notes) · [Checks](scripts/)
