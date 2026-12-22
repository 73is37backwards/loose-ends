# Erdős #835 — Affine overlap elimination and two incompatible real links

15 December 2026. A local necessary test with a genuine strict-separation control, NOT a global exclusion or construction. Companion replay: ../../scripts/check_cross_core_parity.js (plain JS; no dependencies). Builds on adjacent_centers.md §4 and pooled_link_parity.md §1.

## Setup

Consider k=2t, p=k+1, t≥3, s=t−1. Split the ground set into A,B of size 2t−1 and x,y. The known common predecessor cells C are the k-sets L with |A∩L|>t, or |A∩L|=t and x,y both in L. The unknown marker slabs have cells

    F_z(I,J)=(A∖I)∪J∪{z},   I⊆A, J⊆B, |I|=|J|=s, z=x or y.

A primal link fixes I and H⊆B of size s−2, and varies J=H∪{u,v} over edges in V=B∖H, n=|V|=t+2. Its dual fixes J and H'⊆A of size s−2, varying I=H'∪{u,v}; interchange A,B and take complements to see the same model (use the actual physical marker in overlap coordinates; if using complemented triples this swaps the markers). For each marker and vertex the missing colors on the appropriate (k−1)-star, or dual (k+1)-top, are prescribed by C. Thus each color must occupy a perfect matching of the vertices demanding it on each marker, avoiding C-neighbors of that color. The two matchings for one color are disjoint since opposite markers at the same cell are adjacent. Such a pair defines a binary vector on the link's D=2·binom(n,2) marker-edge slots. Call the finite list for color c in link i its menu P_ic. Empty menus already reject. All choices use only the genuinely prescribed C labels and the local link constraints. One selected vector per color must sum to all ones on slots. A common cell across two links needs not just total load one, but the SAME color in each.

## Eliminate every private variable over F₂

In a link i choose one baseline r_ic in each menu. In the color-resolved slot space let r_i stack those baselines. Let B_i have one column for each alternative q in P_ic, equal to q+r_ic in that color and zero elsewhere. Write S_i for summation over colors. The separate pooled parity test is precisely

    A_i u_i = b_i,   A_i=S_i B_i,   b_i=1+S_i r_i.

Every true solution has such a representation. The converse is not claimed: mod-2 affine combinations need not be real choices. Solve locally once, rejecting inconsistency. Let u_i* be one solution and N_i a matrix whose columns span ker A_i. For the set O of shared physical marker slots, let R_i select all coordinates over O with matching color and physical slot order. Then the exact overlap projection of this *relaxation* is

    a_i + W_i,   a_i=R_i(r_i+B_i u_i*),  W_i=im(R_i B_i N_i).

This exhausts the projection by the general solution of a linear system. The combined two-link parity system, with all equalities on shared cells and no additional inter-link edges imposed, is feasible iff

    a_1+a_2 ∈ W_1+W_2.

Indeed, equality gives precisely this equation for two independent kernel corrections. One can exhibit a failed test by a mask w on shared color-slots annihilating both W_i and evaluating to 1 on a_1+a_2. Equivalently wᵀR_iB_i=λ_iᵀA_i for some λ_i, and the two parities wᵀR_i r_i+λ_iᵀb_i disagree. These are checkable against each alternative individually. This distinguishes a shared-cell failure from failure of an individual pooled test, and it is invariant under the baseline choices. Only a criterion for the stated affine systems, not a local-to-global theorem.

## How small can the interface be?

* A primal and dual link intersect iff H⊆J and H'⊆I, and then share exactly the two physical marker slots of (I,J). Two distinct primal links with different I have no overlap. With the same I and |H∖H₂|=d, the common J must contain H∪H₂, giving a shared star of t+1 unmarked edges when d=1, a single unmarked edge when d=2, and none otherwise. Likewise dually.
* For a single unmarked edge, each marker z allows a palette L_z determined by its C-neighbors. It has at most t+1 colors, since one facet alone leaves t+1 slots. All projection differences have even weight in each marker and vanish outside L_z. Drop one coordinate per nonempty palette: at most 2t binary columns remain (16 at k=16). In this ambient space, a full joint difference rank (W₁+W₂ fills both even subspaces) precludes an overlap discrepancy; the control below proves full rank is not automatic. As a stronger necessary test, intersect the affine images with actual ordered choices (e_c,e_d), c∈L_x, d∈L_y, c≠d, at most (t+1)² choices. This can be done simultaneously for all 2·binom(s,2) links through a fixed cell by filtering one small list, without treating affine vectors as assignments.
* For a shared star, the same facet gives the same set of t+1 required colors for all t+1 incident slots per marker. Each projected difference has zero row and column sums there, so removing one row and one column per marker loses nothing. At most 2t² binary coordinates remain (128 at k=16). Nontrivial masks can therefore live on a star without being detected at any one slot. This is a dimension bound, not a claim that such examples occur.
* Three links would require simultaneous restrictions: a link with two interfaces must project its ONE kernel into both interfaces jointly. Pairwise agreement alone need not enforce common choices around a cycle. The two-link example already rules out automatic agreement, so no cycle search is needed to establish separation.

## Genuine two-link obstruction at k=6

Use point numbers 0,…,11, x=0, y=1, I={2,3}, J={4,5}, K={9,10,11}, A=K∪I, B={4,…,8}, H=H'=∅. Primal link cells are K∪T for triples T on {0,…,8}. Dual link cells are (K∪{0,…,5})∖T' where T' comes from a triple on {0,…,8} by replacing 6,7,8 by 9,10,11. Each link has the Johnson adjacency of triples on nine points. In each copy label the 84 triples in increasing order of their integer bit masks (bit j means point j) by these strings:

    primal 012334564045632110255614650231234062340565612610431023456125042163053643402514351026
    dual   521012365404654332104320365601615243614620453250161045236043154062132652514305230146

Each string is an actual LS(2,3,9): every pair sees all seven colors. Use ONLY their C entries as input to the local tests. Each has 54 such cells, their 18 common C entries agree, and the union of 90 known cells is proper. This union includes every C neighbor of each tested slab slot; this is explicitly checked against all 6-subsets. In particular these are not abstract menus. Each pair of perfect matchings for each color on either link is unique, as verified by enumeration using only the respective 54 known cells. Those unique assignments are exactly the corresponding one-marker parts of the two supplied large sets; each fills all 20 slots of its own link.

The full intersection has 20 physical cells, only two of them unknown: K∪J∪{x} and K∪J∪{y}. C allows precisely {0,1} at each. In physical order (x,y) the first link forces (1,0) and the second forces (0,1). Thus W₁=W₂=0 there and the mask on just color 1 at the x-slot certifies the mismatch. The obstruction is stronger than both separate pooled tests combined without identifications. It does NOT beat ordinary forced-label propagation in this particular example.

The fixture was located by comparing normalized six-point restrictions of enumerated 9-point large sets with complemented restrictions, looking for agreement away from two adjacent triples. Reproduction requires only the displayed pair, not any completeness of that search. Neither string asserts a full predecessor coloring: the 90 C-cells are precisely the union of the two tested known neighborhoods, not all 162 common predecessor cells. The control demonstrates the necessity of shared labels and special cases permitting drastic rank loss; there is no argument that a discrepancy must occur for every putative global precursor. No new k is excluded. It would be unwarranted to scale up this search before finding a reason that genuinely global data force deficient, incompatible interfaces.
