# Erdős #835 — Two adjacent predecessor balls: exact replacement and support tests on the common data

Research note, 15 December 2026. A conditional theorem and small controls, not a resolution, no novelty claim. Companion plain JavaScript: ../../scripts/check_adjacent_centers.js. Related: odd_tail_gluing.md, the single-center completion approach, the pointwise interpolation approach. The proof here does not require the global signed-extension or normalized-rank machinery.

## 1. Overlap and result

Let k=2t≥2, p=k+1. Split the ground set into A,B of sizes 2t−1 and markers x,y. Put Q=B∪{x,y}. The centers are A+x and A+y. Write h=|A∖L| for a k-block L; then L=(A∖I)∪J with |I|=h, |J|=h+1 and J⊆Q. Distance to center A+z is h+1−1_{z∈L}. Put s=t−1.

* D₀, the data with h<s, is common to both radius-s predecessor balls.
* Their intersection C adds to D₀ the h=s cells containing both x,y. Their union R adds instead all h=s cells containing **at least one** marker.
* The two slabs R∖C have cells F_z(I,J)=(A∖I)∪J∪{z}, |I|=|J|=s, J⊆B, z=x,y. Induced adjacency on each slab is the Cartesian product of the two Johnson graphs. The only edges between slabs are at equal (I,J).
* R does NOT contain the cells h=s avoiding both markers, or any inverse half. Unresolved cells in the h=s layer are N(T,J)=T∪J, |T|=|J|=t, T⊆A, J⊆B. Complement gives all h>s after this layer.

**Exact replacement.** Every proper p-labeling of R extends uniquely to a proper p-labeling of the entire Johnson graph. Thus two proper predecessor balls agreeing on C glue if and only if their single-marker slabs differ at every paired cell. In particular a complementary-histogram consistency test across the two *completed predecessor balls* cannot reject an otherwise proper R. No such R is known for an admissible k>2.

If p is composite and ℓ its smallest prime divisor, ℓ≤t−1 since p≥ℓ² and ℓ≥3. A (k−ℓ)-set inside A has all its k-extensions in D₀. Every (k−1)-star above it is rainbow, forcing binom(k+ℓ,ℓ)/p blocks of each color above it. This is not integral, since the valuation at ℓ of binom(p−1+ℓ,ℓ) is vℓ(p)−1 by the product formula. Thus it suffices to prove the theorem for prime p.

## 2. Recover the N cells

Fix T⊆A of size t and restrict to blocks containing T. This is a problem on t-sets of P∪B, with P=(A∖T)∪{x,y}, |P|=t+1 and |B|=2t−1. Exactly the t-sets meeting P are already in R. The odd-tail lemma in odd_tail_gluing.md applies. For clarity, for each color define the residual demand u(F) on (t−1)-sets of B by 1 minus the number of known extensions through P with this color. It is binary by properness. For S⊆B with |S|<t, a count of all (t−1)-stars above S on P∪B, subtracting known blocks each t−|S| times, gives

    sum_{F⊇S} u(F)/(t−|S|) = binom(3t−|S|, t−|S|)/p − #known color blocks above S.

Here the division on the left applies to the whole sum. The binomial quotient is integral, as p=2t+1 is prime and 1≤t−|S|≤t. The incidence mapping W from t-sets of B to their (t−1)-facet sums is square and nonsingular over Q: zero facet sums give zero lower sums by double counting; inclusion-exclusion over B∖J then recovers each value at J. The displayed divisibility implies that W⁻¹u is integral by this same inversion. If a=W⁻¹u and v are its sums on (t+1)-tops in B, then for b(z)=z(z−1)/2,

    sum_F b(u(F)) − sum_H b(v(H)) = sum_J b(a(J)).

Adjacent cross terms cancel and diagonal multiplicities are t versus t−1. Thus a is binary since b is nonnegative on integers. Across the colors u sums to p−|P|=t on every facet, so by uniqueness the recovered entries sum to one per cell. This uniquely labels every N(T,J). Distinct T-links overlap only on R. At this point all stars centered at sets meeting A in at least t points are rainbow; properness between distinct T-links is **not** being assumed.

## 3. Top compatibility and the middle cross edges

Fix one color and use z_h(I,J)=1_{color}−1/p on h≤s. Let D_A, D_Q be the operators summing over immediate supersets in the indicated index and U_A, U_Q over immediate subsets. All star equations

    D_Q z_h = −U_A z_{h−1}                                   (0≤h≤s)

hold, using zero at h=−1. Top equations D_A z_h=−U_Q z_{h−1} hold through h<s by properness, and at h=s wherever J meets a marker. For s≥1 let e=D_A z_s+U_Q z_{s−1}. Then

    D_Q e = −D_A U_A z_{s−1} + D_Q U_Q z_{s−1} = 0.

Indeed DU−UD on level j of n sites equals (n−2j)I by counting. This scalar is 3 on both predecessor indices A at t−2 and Q at t−1. The two remaining terms cancel using the previous top and star equations (at h=0, D_A z_0=0). Since e is supported only at J⊆B of size t, the same W injectivity forces e=0. For s=0 there is no such top to check.

Set the other half by complement. This is necessary in any genuine coloring: all sums of a centered column above proper lower subsets vanish by double counting the zero star sums, so inclusion-exclusion over L gives z(Lᶜ)=(−1)^k z(L)=z(L). Stars with fewer than t−1 sites of A now have zero centered sum by the top equations. It remains to check the genuine middle cross edges, in particular exchanges A→B between a single-marker slab and the complementary half.

For a star center R₀∪J with R₀⊆A of size s and J⊆Q of size t the centered sum is

    sum_{I∩R₀=∅, |I|=s} z_s(I,J) + sum_{L∩J=∅, |L|=t} z_s(R₀,L).

The second term uses the complementary labels. The first sum is inclusion-exclusion over H⊆R₀, then iterated D_A z=−U_Q z. Factorials cancel between the two iterated incidences. The result is

    (−1)^s sum_{H⊆R₀, K⊆J, |K|=|H|+1} z_{|H|}(H,K).

The second is inclusion-exclusion over K⊆J, then D_Q z=−U_A z, giving (−1)^t times the identical sum; K=∅ contributes zero by D_Q z_0=0. Since t=s+1 they cancel. All stars are therefore rainbow, including those bridging R and complementary blocks.

## 4. What the common data alone can test

Given proper C, first take s≥1. For a fixed orientation z∈{x,y} and a color c, let a_z(I',J,c) be the remaining 0/1 demand of c on the top (A∖I')∪J∪{z}, |I'|=s−1, |J|=s. Subtract the C cells obtained by dropping z or a member of J. Similarly b_z(I,J',c) is the demand on the star (A∖I)∪J'∪{z}, |I|=s, |J'|=s−1, after subtracting the other marker and the |I| possible A-additions. These are all computed solely from C. A valid slab must have the corresponding facet sums a_z,b_z. Every edge inside a slab or from it to C lies in such a clique: an exchange to C either adds an A-site while removing z or a B-site, or replaces a B-site by the other marker. Thus these demands, one label per cell, and pointwise disjointness of x,y are also sufficient.

Equivalently assign an **unordered pair** of distinct colors to each cell (I,J). Each color must have multiplicity a_x+a_y or b_x+b_y in the corresponding cliques. For a single occurrence the orientation is pinned by the nonzero demand. For two occurrences they must orient the shared color oppositely. The two colors at every cell orient oppositely as well. This gives an exact signed-graph parity test with unary pins, for any candidate support and for either parity of t. It is not a no-search theorem: finding the support itself is the hard part. In particular, feasibility of multiplicities alone does not suffice, as k=4 below shows.

A directly usable necessary test requiring **no** guesses of the full support is available for t≥3. Fix I of size s, H⊆B of size s−2, and c. For z=x,y put a vertex v∈B∖H in V_z whenever b_z(I,H+v,c)=1. Then F_z(I,H+v+w) of color c must give a perfect matching of V_z. Disallow the edge vw whenever a neighbor in C already has c (equivalently, test all its a_z,b_z facets). The two matchings must be edge-disjoint. There are t+2 vertices before deleting zero demands. Apply the transposed version to the A indices using a_z. Reject if a required pair of matchings is absent. Any forced edge may propagate to the other links and other colors. At k=16 each local test is on at most 10 vertices, but the **number** of links is large. Neither an isolated admissible pair nor independent success on every link guarantees a global solution.

The analogous necessary test using only D₀ is a triangle decomposition: for fixed I and H⊆Q of size t−3, each pair e in Q∖H is available to c unless some (A∖I+i)∪H∪e with i∈I already uses c. These forbidden edges come from t−1 partial matchings. The available graph on t+4 sites must decompose into triangles, one per c-block (A∖I)∪H∪triangle. Check the other facets as well. Each proposed extension implies those decompositions; their existence separately is not asserted sufficient.

## 5. Controls without full-palette search

k=2: C is empty. The two adjacent centers require distinct labels, the third is forced on A plus the remaining site, and complement finishes the three-coloring.

k=4: C consists of the two centers and the two three-cell pencils formed by adding one B-site to A or removing one A-site from A+x+y. The center colors are 0,1. Each pencil uses 2,3,4 once; index each of the two axes by its pencil color. On a row or column indexed i, the pair array needs each center color once, the color i zero times, and the other peripheral colors twice each. A peripheral color c must therefore fill its whole 2×2 square avoiding row and column c. The diagonal cells are full, and the two center labels must divide the off-diagonal cells as two derangements. These two supports satisfy every unoriented multiplicity. But each 2×2 peripheral square has to orient as a checkerboard, making the two opposite off-diagonal occurrences agree in orientation. Since each center color can occupy only the opposite marker slab, the center assignment would be symmetric off the diagonal: a fixed-point-free involution on three points, impossible. This is a parity obstruction, not a linear contradiction.

k=6: A has size five and Q seven. Normalize the rainbow star above A by naming its colors with the sites Q. For each c∈Q, its edges on (A−i) plus two Q-sites form a perfect matching M_i on Q∖{c}, forced by the stars on (A−i)+v. Across i these partition K₆ by properness. For every i,j, all c-triples on A−i−j must cover once the edges outside M_i∪M_j. This deleted pair of matchings is a six-cycle on Q∖{c}. Equivalently the available graph is a triangular prism plus the universal pole c. The unique triangle decomposition uses the two triangular faces and the three cross edges joined to c: there are five triangles in the decomposition, three through c, and the prism has only two triangles. In particular the xy, x-only, y-only sectors are forced. The checker independently deduces those sectors from the two link matchings, without assuming that any unmarked triangle exists. For each of the 60 unordered disjoint matching pairs and each pole type c=x,y,other it tests all allowed xy incidences, then the x-only and y-only perfect matchings with disjointness, obtaining one joint choice in every case.

There are 6·5!=720 pointed choices per pole. For poles 0=x,1=y,2 any third, normalize pole 0's matching system: even restricting to permutations fixing all three poles individually, we reach all six unordered factorizations (the checker uses all 24 permutations of sites 3…6); reorder A to fix the pointers. For the other two poles, 124 choices each avoid the first on the pair layer, and 2,088 ordered pairs of choices are mutually compatible there. Requiring disjointness also on forced xy triples leaves 64 pairs. Including triples containing x leaves zero. Hence the extra sectors really do reject traces not excluded by the checked common cells of those **three colors**. This does not claim that a full proper C with seven colors exists, and the small exclusion is already known by other methods.

## 6. Reproduction

Run the companion source as ordinary JavaScript (e.g. node ../../scripts/check_adjacent_centers.js). It verifies all control counts, and independently tests the odd-tail reconstruction and every resulting star including cross-stars on signed products of each noncrossing perfect matching, respectively 2,14,132 cases at k=2,4,6. The sizes (|C|,|R|) are (0,2),(8,26),(162,362). The identities in §§2–3 are proved generally, not inferred from these checks. No prime p>7 has been excluded by this work.
