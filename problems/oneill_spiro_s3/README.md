
# Convex geometric $S_3$ saturation

Source: Jason O'Neill and Sam Spiro, [*Saturation problems in convex geometric hypergraphs*](https://doi.org/10.1016/j.ejc.2023.103702), European Journal of Combinatorics 110 (2023), 103702. See Figure 1 and Conjecture 2 of the [2021 preprint](https://arxiv.org/abs/2109.09931).

Two triangles on a strictly convex polygon form $S_3$ if they share exactly one vertex and the two sides opposite it cross properly. A family is saturated if it contains no $S_3$, but adding any missing triangle creates one. The conjecture predicted that the minimum size of such a family is $\Theta(n\log n)$.

**Status: disproved (❌).** The minimum is between $n$ and $3n-8$ for every $n\ge4$, so its growth is linear. The exact minimum is not determined.

## Proof sketch

1. Label the vertices $0,\ldots,n-1$ cyclically. Take all $\{0,1,j\}$ for $j\ge2$, all $\{0,i,i+1\}$ for $i\ge2$, and all consecutive triples $\{i,i+1,i+2\}$ with $i\ge1$.
2. A consecutive triple can never occur in $S_3$. All other selected triangles share $0$ and their opposite sides do not cross.
3. For a missing $\{0,b,c\}$, the witness is $\{0,1,b+1\}$. For a missing $\{a,b,c\}$ with all three labels positive, take $\{0,b,d\}$, where $d=b+1$ or $b-1$ is strictly between $a$ and $c$.
4. All $n$ cyclically consecutive triangles must occur in every saturated family, giving the lower bound.

## Lean

| Main theorem in [lean/main.lean](lean/main.lean) | Statement |
|---|---|
| `ConvexS3.exists_saturated_fan` | For $n\ge3$, a duplicate-free saturated list of length $3n-8$. |
| `ConvexS3.linear_order_of_growth` | For $n\ge4$, every saturated list has length at least $n$, and a list of length $3n-8$ exists. |
| `ConvexS3.refutes_logarithmic_lower_bound` | Given $k,N$, some $n\ge N$ has a saturated family of size $m$ with $km<n\lfloor\log_2 n\rfloor$. |

Run `lake build problems.oneill_spiro_s3.lean.main`. The proofs use Lean 4's standard library and no additional mathematical hypotheses. See the [article](paper.pdf) for the geometric formulation.

## Scripts

| Script | What it checks | Result |
|---|---|---|
| [verify.py](scripts/verify.py) | Integer orientation tests on a convex parabola for every order from 3 to 36 | 57,222 selected pairs and 64,328 missing triangles checked; removing a mandatory boundary triangle is rejected. |

Run `python3 scripts/verify.py` without `-O`. This is a finite check, not an ingredient of the general proof. Build [paper.tex](paper.tex) with two passes of `pdflatex`, or with `tectonic paper.tex`.

## Prior and independent work

O'Neill and Spiro posed the conjecture in 2021 and published their bounds in 2023. [Lin (2026)](https://arxiv.org/abs/2612.28583) studies the different problem of finding the *largest* $S_3$-free family. Searches by title, arXiv identifier, DOI and problem name on 20 December 2026 did not identify an earlier refutation; this is not an absolute priority claim.
