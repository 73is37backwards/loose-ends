# Automatic extension through an odd tail, in all dimensions

Written proof to the gluing subproblem of Erdős #835, 2026-12-14. It does not prove existence or nonexistence of a coloring for #835. No novelty claim relative to the literature.

## 1. Binary incidence lemma

Let U have n sites and let y be any integer weighting of its s-subsets. Put
  u_F = Σ_{B⊃F, |B|=s} y_B    for |F|=s−1,
  v_H = Σ_{B⊂H, |B|=s} y_B    for |H|=s+1.
For every integer z write b(z)=z(z−1)/2≥0. Then
  Σ_F b(u_F) − Σ_H b(v_H) = (2s−n) Σ_B b(y_B).                         (1)
Indeed, in b(Σ y_i)=Σ b(y_i)+Σ_{i<j}y_i y_j every distinct adjacent pair of s-blocks occurs once via its intersection and once via its union; no other distinct pair occurs. The diagonal multiplicities are s and n−s. This also proves the identity over the reals, but its positivity conclusion needs integrality.

If n<2s and u is binary, then (1) has a nonpositive left hand side and a nonnegative right hand side. Both are zero, so y and v are binary. In the critical case n=2s, only v is forced to be binary and there is no such conclusion about y. This is the exact limitation for the full problem.

## 2. A decomposition theorem with no palette assumption

For |U|=2s−1, every simple (s−1)-uniform hypergraph G with
  d_G(T) divisible by s−|T| for each T⊆U with |T|<s
has a unique edge-decomposition into the complete boundaries of s-subsets.

Proof. Write W for the matrix taking y to its facet sums u. W is square and nonsingular over Q. If all facet sums vanish, double counting implies that all extension sums through subsets T of size <s vanish. Inclusion-exclusion over U\B, of size s−1, then gives y_B=0. Solve Wy=1_G over Q. For every T of size <s,
  Σ_{B⊇T} y_B = d_G(T)/(s−|T|),
since each B above T contains exactly s−|T| facets above T. Consequently
  y_B = Σ_{T⊆U\B} (−1)^|T| d_G(T)/(s−|T|)                            (2)
is integral by the assumed divisibility. By (1), y is binary, and hence is the required unique decomposition. Conversely those divisibilities are necessary by the same incidence count.

By padding with isolated vertices the same conclusion holds on any n≤2s−1. For s≥2 no recovered block can contain an isolated vertex, since it would cover a facet through that vertex. The order threshold cannot be increased in general: at n=2s the two parity halves of the transversals of s disjoint pairs have identical binary facet sums and give distinct decompositions. Even existence can fail at n=2s; e.g., s=3 and a 6-cycle meet the divisibilities but have no triangle decomposition.

## 3. Exact extension criterion

Fix 2≤s≤k and p=k+1 prime. On a (k+s)-set choose P of size m=k−s+1 and let U be its complement, |U|=2s−1. Every proper p-coloring of the induced Johnson graph on all s-sets meeting P extends uniquely to an LS(s−1,s,k+s) with these p labels. In particular it suffices to give its labeled (s−1)-block links at the sites x∈P so that they coincide on common blocks and have pairwise distinct colors at the blocks T+x for every single (s−1)-set T⊆U. These are exactly the overlap and ordinary cross-star checks; there are no other compatibility conditions.

Proof. For any one color c, let G_c contain the (s−1)-sets F⊆U not already extended by c to one of the known blocks F+x. Since the partial coloring is proper, its demand is either zero or one and equals 1 minus the number of such known extensions. Stars centered outside U are already rainbow because they contain all p extensions. For T⊆U of size t<s, count all (s−1)-centers containing T on the original (k+s)-set and subtract the contributions of known c-blocks over T, each weighted s−t. The result is
  d_{G_c}(T) = binom(k+s−t,s−1−t) − (s−t)·#{known c-blocks containing T}.
The first term divided by s−t is binom(k+s−t,s−t)/p, integral since 1≤s−t≤k=p−1 and the numerator of the binomial contains p while the factorial denominator does not. Therefore §2 applies.

The resulting unique binary y_c on U solve all missing star equations. Since every internal facet had m distinct known colors, Σ_c 1_{G_c}(F)=p−m=s, exactly the number of its internal extensions. The all-ones vector on s-subsets of U consequently solves the sum of those systems, and uniqueness gives Σ_c y_c(B)=1 for every B. This proves that the binary decompositions form a genuine coloring. Nothing here assumes a solution exists outside the given links. For a single Steiner class the same proof works without the palette-sum step if all known stars meeting P are covered exactly once and all internal facets are covered at most once.

The p-prime assumption here only ensures the displayed divisibilities; it can be replaced by them. Moreover an arbitrary tail of size at most 2s−1 has at most one extension by the same argument. For a smaller tail consider the exact residual facet sums: the existence of binary decompositions per color and the injectivity of W by padding imply the same automatic-extension assertion.

## 4. Consequences and explicit stopping point

* At s=k, |P|=1: the familiar one-point recovery is a special case. For s=k−1 this takes two compatible links; at s=k−2 it takes three, and so forth. It does not assert that a single smaller design is enough at these stages.
* For s=6, k=16, m=k−s+1=11. Precisely eleven labeled LS(4,5,21) links on a 22-set with their respective marked site deleted suffice for an LS(5,6,22) if they agree on common blocks and the eleven colors on T+x are distinct for each of the 462 five-subsets T of the remaining eleven sites. Formula (2) then uniquely recovers the other 462 six-blocks. No further nonlocal collision test is needed.
* For #835 one may use the ballot family from 835-gluing-odd-tail.md, §3: choose the order 1,…,2k, anchor by every A={a₁<…<a_d} with a_i≤2i−1, and take P_A=[2d+1]\A. Each node at depth d has the links A+x for x∈P_A. Starting with only the labeled size-five leaves, impose overlap and ordinary conflicts at each parent, using the reconstructed children before moving up. There is no branching outside the initial data. At k=16 there are 58,786 leaves, on 75,192,291 distinct known k-blocks, not 129,024,480 leaves. This does not imply a practical solver. It also does not imply that merely coloring a ballot-induced subgraph properly is sufficient at all subsequent stages.
* A potential obstruction now has to prevent ordinary cross-star disjointness somewhere, or prevent the links themselves. The alternating energy of the earlier proof cannot be an independent higher-order obstruction under these hypotheses. There is still no witness for any k>2 and no uniform impossibility proof.

## 5. Checks

The complete general proof is (1) and (2), not a computation. The earlier finite controls in 835-gluing-odd-tail-check.md and 835-gluing-divisible5-check.md independently motivate the conclusion but are superseded as proofs. In the K6 test, normalized overlap-only tuples pass in 12 of 216 cases, exactly the conflict-free ones. The LSTS(9) example recovers all ten withheld triples. A direct additional check of (1) and the threshold examples is in the companion note.
