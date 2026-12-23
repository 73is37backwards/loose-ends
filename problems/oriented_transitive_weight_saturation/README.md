# Exact oriented saturation for weighted transitive blow-ups

**Source:** [Bošković–Keszegh, §3 and Question 4.4](https://arxiv.org/html/2610.18600v1#S3).  
**Status:** Exact eventual value for all positive weights; checked in Lean.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

Take at least two ordered independent parts of positive sizes, with every cross arc pointing forward. Add a disjoint directed arc to the pattern. A host is saturated if it avoids this non-induced pattern and adding either direction on any missing pair creates it.

If the part sizes sum to $r$, the minimum is $E=\binom{r+1}{2}$ for every $n\ge2E$. For example, sizes $(1,3,1)$ give a minimum of 15 arcs for $n\ge30$. The threshold is not claimed to be best possible. This covers transitive bases, not the whole of Question 4.4.

## Prior work

Claim 3.5 gives the transitive-tournament upper construction. The [earlier balanced classification](../oriented_tournament_blowup_saturation/) includes equal part sizes. The contribution here is the matching lower bound for arbitrary positive sizes.

## Verification and files

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean exact-value theorem](lean/main.lean) · [Independent examples](scripts/check_examples.js)
