# Most-represented-fiber extension: verification and exact correspondence

## Theorem and original source
Freiman and Stanchescu, *On a Kakeya-type problem*, Functiones et Approximatio Commentarii Mathematici **37**(1) (2007), 131–148, [doi](https://doi.org/10.7169/facm/1229618746), defines the union of the difference fibers corresponding to the m sums having largest ordered representation counts. Remark 4.2 (p. 147, author PDF p. 17) asks for sharp bounds and extremal structure for m≥4. The 2009 follow-up treats planar near-extremizers at m=3; the 2011 *Sets with several centers of symmetry* reports exact planar four-center optimum and extremal structure. We do not claim novelty for m≤4. The uniform fixed-m deficit exponent is established; exact leading coefficients and extremizer classification are not. Priority searches and limitations are documented in the shared priority record.

## Literal statements
- `IsPopular A S`: ∀ s∈S, positive number of ordered pair representations of s in A×A and at least as many as every t∉S. Every chosen sum is realized; all diagonal and nondiagonal ordered pairs are permitted, and all ties permitted.
- `freiman_stanchescu_popular_optimum n m hm hn`: if m≥2 and n≥5^(Nat.clog 2 m), with d=Nat.clog 2 m, there exists an actual greatest feasible difference cardinality K, with n^(1−1/d)/(32m²) < mn−K ≤3md n^(1−1/d).
- `popular_box_all_ties`: for integer N≥3, natural d>0, n≥(2N−1)^d, there exists a finite integer set A of size n with exactly 2^d tied top sums (encoded centers in the box), their common representation count (2N−2)^d, and for **every** most-popular S of size ≤2^d, exactly |S|(2N−2)^d different differences. No tie-selection convention affects the construction.
- The upper bound invokes the previously verified arbitrary-restricted-pair upper inequality applied to the full fibers of S. This is a proved Lean import, not an external premise.

## Lean verification
Pinned repository Lean 4.36.0 and Mathlib. Six additional modules independently compiled with warning-as-error in dependency order, all main declarations audited with only propext, Classical.choice, Quot.sound. No sorry/admit/native_decide/additional axioms.
- PopularInterval: punctured interval and exact two maximal representation counts.
- PopularBox: Cartesian product count, radix embedding, maximal center sums.
- PopularDiff: disjoint difference fibers, actual full ordered-pair graph.
- PopularPadding: new distant integers preserve old fibers, all newly introduced sums have at most 2 representations.
- PopularMain: finite optimum, real-power upper and lower inequalities for n≥5^d.
- PopularTie: exact characterization of tied maximal fibers and independence of their selection.

## Exact checks
`python3 problems/freiman_restricted_deficit/scripts/verify_popular.py`:
```
Verified 98 intervals, 10 integer boxes, 611 top-fiber subsets, 50 actual padding steps, 66198 exact arithmetic examples.
```
This recomputes all ordered sums in the tested integer boxes and padded sets, verifies old fibers and exactly tied centers, enumerates all choices up to 2³ centers and representative choices for 2⁴, and verifies the real-power bounds via equivalent exact integer powers.

## Review
Independent mathematical and source correspondence audit by another AI agent passed. It identified the 2011 prior work, which is now explicitly credited. Both the original and companion papers compile twice without warnings. All five pages of the updated original and all four pages of the companion were visually checked without clipping or missing content. No human authorship or completed human peer review is asserted.
