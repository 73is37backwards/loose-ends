# Erdős–Nathanson: minimal bases with divergent representation counts

**Source:** [Erdős and Nathanson, *Problems and results on minimal bases*](https://users.renyi.hu/~p_erdos/1987-25.pdf#page=6), p. 92 (1987), [DOI](https://doi.org/10.1007/BFb0072974).\
**Status:** Proved for every order at least 3; earlier work covers orders 5 and above.

## Statement and result

A set $A$ of nonnegative integers is a minimal asymptotic basis of order $h$ if every sufficiently large integer is a sum of $h$ terms of $A$, but no proper subset has this property. Write $r_h(n)$ for the number of nondecreasing $h$-term representations of $n$; repetitions are allowed. The authors suggested that a minimal basis of order $h\ge3$ with $r_h(n)\to\infty$ should be obtainable.

For every $h\ge3$ we construct such a basis. Successive finite stages cover a longer interval with arbitrarily many representations. Each stage also provides an integer whose every representation contains a prescribed old element. Isolated tags and complementary large terms enforce this condition, and later stages cannot change those representations. Scheduling every element infinitely often gives minimality.

## Prior work

[Erdős, Nathanson and Tetali (1995)](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1995-84.pdf) use a bounded per-element representation count, which forces bounded counts on infinitely many private witnesses of a minimal subbasis. [Davis (2026)](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-nathanson-simultaneous-orders) constructs simultaneous minimal bases of adjacent orders $h-1,h$ for $h\ge5$, implying divergence in those orders; earlier constructions by [Henriksson](https://doi.org/10.5281/zenodo.24970816) and [AAdityaisme](https://github.com/AAdityaisme/open-math-problem/blob/54ad63b49fad50ca91f5117bcb874172e3512e50/erdos-881/order5-proof.tex) give it at higher orders. [Nistal (2026)](https://aixiv.online/abs/2612.05538) and [Davis’s later four-basis](https://itsdavis.com/solved-conjectures/results/sidon-four-basis/sidon/) use infinitely many witnesses with just one representation. We found no equivalent earlier answer for orders 3 and 4.

## Verification and files

[Lean](lean/main.lean) verifies the finite construction, all integer coverage, persistence of the witnesses, minimality against every proper subset and divergence of the exact count of nondecreasing representations, with no external mathematical premises.
