# Nathanson: incomplete coefficients and arithmetic-progression minimisers

**Source:** [Nathanson, Section 6, Problems 1–2 (2007 preprint; 2008 journal)](https://arxiv.org/abs/0708.2304v2).\
**Status:** Refuted. Counterexamples to the proposed necessity of coefficient completeness; exact extremal values and all minimisers for an infinite family.

## Statement and result

For a finite set of integers, start with the form with coefficients 1, 2 and 5. Recursively double every coefficient and append 1. For the resulting weights at step r, the total is `U = 9·2^r − 1`. The least number of values on a k-element set is `U(k − 1) + 1` for every `k ≥ 3`, attained exactly by arithmetic progressions. The subset sum `4·2^r` is missing from each coefficient sequence.

This answers the necessity subquestion in Problem 1 negatively and gives counterexamples to Problem 2 for each fixed `k ≥ 3`. The broader classification in Problem 1 is not settled here.

## Prior work

Nathanson proved the sufficiency of coefficient completeness (Theorem 4), the pair count (Lemma 3), and a block lower bound (Lemmas 2–3, as in Theorem 3). The general dilate-sum estimates of [Bukh (2008)](https://arxiv.org/abs/0711.1610v3), Theorem 2, and [Shakan (2016)](https://arxiv.org/abs/1402.4721v7), Theorem 1.1, give asymptotic and constant-error bounds. The exact unequal-gap triple bound and parity lifting here give an exact infinite family. A literature screen located no earlier answer with these coefficients; priority is not guaranteed.

## Verification and files

[Base result (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/nathanson_incomplete_coefficients/paper.pdf) · [Infinite-family extension (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/nathanson_incomplete_coefficients/family.pdf) · [Lean](lean/) · [Independent checks](scripts/) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/nathanson_incomplete_coefficients/verification.md)
