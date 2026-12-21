# Damásdi–Frankl–Pach–Pálvölgyi Conjecture 4.1: nearly-Ramsey triangles

[Gábor Damásdi, Nóra Frankl, János Pach, and Dömötör Pálvölgyi, *Monochromatic configurations on a circle*](https://escholarship.org/uc/item/0m9511tt), Combinatorial Theory 6(2) (2026), [DOI 10.5070/C6.68671](https://doi.org/10.5070/C6.68671). [Conjecture 4.1 in the linked version](https://arxiv.org/html/2504.10687v2#S4); first arXiv version, 14 April 2025.

**Status:** Proved and checked in Lean 4.

## Statement and result

A triangle on a circle of circumference one is specified by its consecutive arc lengths $0<a\le b\le c$ with $a+b+c=1$. Exact copies allow any rotation and any ordering of the three gaps. The triangle is **nearly-Ramsey** if for every two-colouring and every $\varepsilon>0$, there are three distinct points of one colour, each at chord distance at most $\varepsilon$ from the corresponding vertex of some exact copy. The colouring is arbitrary, and no exact monochromatic copy is required.

The triangle is nearly-Ramsey **if and only if** $c=1/2$ or $(a,b,c)$ is one of

$$
 \frac17(1,2,4),\qquad \frac18(1,2,5),\qquad
 \frac1{12}(1,2,9),\qquad \frac1{12}(2,3,7).
$$

The paper uses decreasing gap order; $c$ here is its $d_1$. Its Theorem 1.6 proves that the listed triangles are nearly-Ramsey. The missing direction rules out all other triangles, even by a colouring with alternating equal intervals.

## Proof sketch

1. If an integer multiplier sends all three gaps to fractional parts in $(0,1/2)$, the new gaps sum to one. The image of any exact copy then lies in no closed semicircle. Colour according to the half-circle of the multiplied point. Compactness gives a positive margin of avoidance even for approximate copies.
2. For rational gaps with denominator $q$, look for a point of $\mathbb Z^2+\mathbb Z(a,b)$ in a small triangle strictly inside the region of successful fractions. If that region is missed, a reduced planar basis gives a nonzero integral normal of squared norm at most $29$. An exact check supplies a usable line segment for each of the $84$ normals not excluded by the hypotheses. For $q\ge99$, rounding along the line reaches a lattice point inside that segment.
3. For $q\le98$, check all $21{,}687$ sorted primitive triples not having largest gap $1/2$. Exactly the four listed rational triples lack a multiplier. Simultaneous rational approximation with a strict margin transfers the result to all real triples outside the list.
4. For the known positive direction, a nonconstant colouring has a point arbitrarily close to points of both colours. Two diameters give the $c=1/2$ family. The remaining cases follow from finite polygon checks with this point at vertex zero. Perturbing it makes the three vertices monochromatic.

## Lean

The statement in the original order, with all four triples on the right, is `NearlyRamseyCircle.conjecture41`. In the ascending notation above the corresponding theorem is:

```lean
theorem classification_chord (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (sum : a + b + c = 1) :
    NearUnitPerimeterDistinct a b c ↔ ListedPair a b
```

The left side uses actual Euclidean chord distance rescaled to perimeter one, weak tolerance inequalities, arbitrary two-colourings, and distinct approximate vertices. The right side needs only $a,b$ because $c=1-a-b$. The companion `classification` theorem uses the equivalent circle quotient model. The bounded denominator cases, normal segments, and positive polygon certificates are checked by kernel reduction.

| File | Contents |
|---|---|
| [finite.lean](lean/finite.lean) | Bounded denominators, normal directions, and positive polygon certificates |
| [analytic.lean](lean/analytic.lean) | Alternating colourings, simultaneous approximation, and transfer from rational to real gaps |
| [geometry.lean](lean/geometry.lean) | Reduced basis, planar covering estimate, and rounding on a lattice line |
| [rational.lean](lean/rational.lean) | Integer basis and the rational multiplier argument for all denominators |
| [main.lean](lean/main.lean) | Both directions of the classification and the literal chord-distance formulation |

From the repository root, with the pinned Lean and Mathlib version 4.36.0:

```bash
lake exe cache get
lake build problems.dfpp_nearly_ramsey_triangles.lean.main
lake env lean .github/axioms.lean
```

## Scripts

The finite certificates are part of Lean; the script is an independent check.

| Script | What it checks | Result |
|---|---|---|
| [`check_certificates.py`](scripts/check_certificates.py) | Bounded denominators, normal directions, and positive polygon colourings | 21,687 primitive triples with four listed failures, 84 normal witnesses plus 12 exclusions, and all 4,288 colourings |

Run `python3 problems/dfpp_nearly_ramsey_triangles/scripts/check_certificates.py`. A deliberately exaggerated normal-segment margin was rejected at the direction $(-5,-2)$.

## Prior and independent work

Damásdi, Frankl, Pach, and Pálvölgyi proved the positive direction in Theorem 1.6 and proposed the full classification in Conjecture 4.1. They also suggested uniform alternating colourings for the converse and settled some cases, including triples with all three gaps irrational (see the discussion following Observation 4.2). The new argument covers every unlisted triple. The earlier [EuroComb proceedings version](https://journals.muni.cz/eurocomb/article/download/35578/31455/58968#page=5) already states the same conjecture. A search in December 2026 by title, arXiv identifier, and nearly-Ramsey terminology found these sources but no earlier proof of the converse. This is not a priority guarantee.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)
