# Erdős #835 — A small pooled matching filter, including a parity obstruction

Research note, 15 December 2026. Companion ../../scripts/check_pooled_link_parity.js. Conditional test, not a resolution. It gives a strict separation on the whole local k=6 common-data neighborhood, and a stronger separation from forced-edge propagation on **abstract** residual domains. The latter is not claimed to come from a full C, even locally.

## 1. Local data and the two tests

Use adjacent_centers.md §4, t≥3, k=2t, p=k+1, s=t−1. For I⊆A of size s, H⊆B of size s−2, write V=B∖H, n=|V|=t+2, and D=({x,y}×E(K_V)). For each color c let P_c be all allowable disjoint pairs of perfect matchings on the prescribed subsets V_x(c),V_y(c), respecting all known forbidden cells. Treat a pair as a 0/1 vector in D. These are **local** domains, not choices of graphs for any other H. If any is empty reject as before. Independently of choices one has Σ_c deg_{z,v}(P_c)=n−1 for each vertex in each copy: precisely that many colors remain available. Any extension of C must select a pair q_c in each P_c with

    Σ_c q_c = 1_D.                                             (1)

This is the missing capacity constraint, not a claim that independently solving (1) on every link suffices. Apply the same tests with A and B transposed.

**Cut/Hall test.** Any cost vector w on D satisfies

    Σ_c min_{q∈P_c} ⟨w,q⟩ ≤ Σ_{d∈D} w_d ≤ Σ_c max_{q∈P_c} ⟨w,q⟩.

For one marker z and any subset U⊆V use the indicator of the crossing edges, with target |U|(n−|U|). For a set of slots S one may instead count the colors obliged to contribute one or several slots to S. Compute minima on *pairs*, not on each matching separately. Singletons recover forced-edge overloads. A violation is a short checkable certificate. Validity for all real costs is equivalent to fractional feasibility, not integral feasibility.

**Parity test, without guessing weights.** Choose any baseline r_c∈P_c. Over F₂ form rows q+r_c for all other q∈P_c, and target vector b=1_D+Σ_c r_c. Necessarily b lies in their span, by (1). Failure is equivalent to a mask W⊆D on which the parity of the number of selected slots is fixed for each color but those parities sum to the wrong parity for |W|. A separating mask is recovered by ordinary elimination. This is stronger than real costs in some examples, not claimed to dominate real costs in all cases. Absence of a parity obstruction is not an existence proof. The integer difference lattice also gives versions over other primes.

**Compression.** Every difference row and b has even degree at each vertex in each copy. Delete all edges of one fixed spanning tree per copy before elimination. On the even-degree subspace this projection is injective, since an even subgraph supported on a tree is empty by leaf peeling. Thus a test on the full pooled menu needs only (n−1)(n−2)=t(t+1) binary columns, i.e. 72 at k=16. Indicator masks can be lifted by putting zeros on tree edges. The row space can be streamed: a complete rank of t(t+1) settles this test positively and ends the scan. Use it at sparse links or after domain propagation rather than over all links blindly. On dense links with many matching choices a pivot basis may fill very quickly. For small n one can also remove any *particular* q whose selection makes the residual parity test fail on the other colors, then propagate reductions to repeated cells on other H. This is a safe pruning step; no claim about speed of a full search.

## 2. Concrete k=6 control with all colors, not just three

Fix the core (A∖I)∪H, of size k−3. The nine remaining sites split into Q={0,...,6}, with x=0, y=1, and I={7,8}. For k=6, H is empty. All data of C in this link consist exactly of the triples meeting I and the five triples 01v, v=2,...,6. The neighboring C cells inspected for one of the tested slab slots are precisely those in this link: H has no sites to remove. Normalize 78v to color v for v=0,...,6. Give 7uv and 8uv the following color strings in lexicographic order of pairs uv⊆Q; f is for 01v in increasing order.

    F = 214365056346543012210
    G = 451632605234301265104
    f = 36150

Every known pair of sites sees distinct colors across prescribed triples. In particular both complete one-site links are 1-factorizations of K₈ and 01 is fully rainbow. All seven individual domains P_c have exactly one pair; this is independently checked by enumerating the allowed perfect matchings on each marker, **not** assuming a completion with unmarked triangles. Yet both 0 and 2 require x24. In fact on the x copy, with U={2,4}, the sum of maximal crossings is 4 rather than 6. The y copy is filled exactly. This is a genuine distinction between all individual matching tests on this link and pooled consistency. Here single-edge propagation already finds the failure; there is no assertion of an example on all 162 cells of C. Positive control: same F, replace G by 351624605424301265103 and f by 46150. The paired choices now fill every slot, and unmarked triples in lex order have colors 1506423645. These 84 triples give a full LS(2,3,9) on this link; all 36 pairs are checked, **not** a global solution at k=6.

## 3. Why add parity after propagation? A fractional decoy

This section concerns an abstract link menu only. It has the right dimensions at k=10 (n=7,p=11), degrees, marker disjointness and palette counts, but is **not** asserted to be produced by proper C data. This separates logical filters for residual menus rather than proving new global exclusions.

Write V=U∪{5,6}, U=Z/5Z. For each c∈U take V_x(c)=V_y(c)=U∖{c}. Forbid the matching of pairs a+b=2c in U. The remaining graph on those four vertices is a four-cycle. Its two alternating perfect matchings consist respectively of two edges of the original pentagon (step 1) and two diagonals (step 2). The marker pair must choose one matching on x and the other on y. Every edge inside U is offered to exactly two colors: its two endpoints and the midpoint are the three excluded colors. For i=0,...,4, j=i+1 mod 5, use extra color 5+i with the fixed x matching {i5,j6} and y matching {j5,i6} except that y receives {56} for i=0. Color 10 gets x:{56}, y:{15,06}. These fill all external edges, with no conflict. Every vertex in every copy now demands exactly six colors. The xyv palette in vertex order can be 0,1,5,10,4,2,3, avoiding both required marker vertex sets for that color.

As an additional arithmetic check, in actual link data let e_c record whether xy has its c-extension in I and let r_{z,c} count triples of color c with z and two I-sites. Examine the c-matching above z against each i∈I: the number of excluded V-sites from I is |I|−2r_{z,c}−e_c, and xyv excludes another 1−e_c. Thus |V_z(c)|=2+2(r_{z,c}+e_c), Σ_c r_{z,c}=binom(|I|,2). The example meets these scalar constraints with e_c=1 for c=6,7,8,9. This does not certify realizability of the full I-links.

On the 20 internal marker slots no color is forced. All external slots are fixed consistently. Each individual vertex admits a simultaneous assignment of the x and y colors on its incident edges (also verified by a small search). Giving each internal orientation probability 1/2 is a fractional solution of (1), so **all real-weight inequalities pass**. Nonetheless every color uses an even number of x-pentagon edges, but five would be needed. This is the parity obstruction above. The example illustrates why applying only forced edges, single-vertex Hall tests or real-cost separations is insufficient for arbitrary residual menus. Whether this *stronger* separation survives on a genuine C-link with multiple choices remains open.

## 4. Replay and scope

Run node ../../scripts/check_pooled_link_parity.js (or ordinary JS supporting BigInt). The checker verifies both k=6 link fixtures directly from their color strings, finds parity certificates using compressed elimination, and verifies the abstract fixture's vertex, disjointness, scalar, fractional and mod-2 claims. k=2,4 have no H of this type. No global exclusion, valid full predecessor, or originality claim here.
