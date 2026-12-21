# Oriented saturation with one doubled tournament class

[Paper](paper.pdf) · [TeX source](paper.tex) · [Lean proof](lean/main.lean) · [Independent check](scripts/check_carousel_census.js) · [All results](../../RESULTS.md)

Start with a prime tournament $Q$ on $q\ge 3$ vertices. Replace one vertex by an independent set of size $2u$, and each of the others by one of size $u$, where $u\ge 2$. Add a disjoint directed edge to the pattern. In a saturated host, the pattern is absent but inserting an arc in either direction on any nonadjacent pair creates a copy.

* If $Q$ is a carousel, the minimum is $\binom{q+2}{2}u^2$ for sufficiently large hosts. A carousel on odd $q$ is a cyclic ordering in which each vertex points to the next $(q-1)/2$ vertices. The saturated host with at least two isolated vertices is forced, up to isomorphism: its active part is the carousel on $q+2$ vertices with every class of size $u$.
* Otherwise saturation grows linearly in the number of host vertices. For example, the bounded case with $q=3$ uses five equal groups in the host, even though the pattern has three groups.

This is a classification for prime bases with this weight pattern, not for all weighted blow-ups. The paper distinguishes earlier directed-triangle and balanced constructions from the new necessity and rigidity statements.

## Verification

Lean 4.36 and Mathlib 4.36 verify the exact classification by a prime parent with specified deletion cards and the explicit carousel witness and eventual minimum. The identification of all possible parents as carousels uses the external critical-tournament classification of Schmerl–Trotter together with the argument in the paper. The JavaScript program is an independent finite check, not the proof.

```sh
lake build problems.oriented_double_weight_saturation.lean.main
node problems/oriented_double_weight_saturation/scripts/check_carousel_census.js
```

Compile the TeX source twice with a standard LaTeX installation to reproduce the paper.
