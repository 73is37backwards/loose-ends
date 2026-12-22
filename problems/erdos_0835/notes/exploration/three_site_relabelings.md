# A restriction on signed three-site relabelings

Let $h$ be the indicator of an $S(k-1,k,2k)$. Call the sum above a $(k-1)$-set a star sum. Let $L_3(h)$ be the integer span of relabelings of $h$ by permutations supported on at most three sites.

**Proposition A.** For even $k\ge 6$, an element of $L_3(h)$ vanishing on the support of $h$ must have star sum divisible by $k/2$. Every multiple of $k/2$ occurs among such *signed* weights. Thus this restricted construction cannot produce an index-one or index-two mate. The proposition is not a restriction on arbitrary weights or relabelings.

## 1. Proof of Proposition A: balanced cut divisibility

Let δᵢⱼ(B) be one when the balanced cut (B,Ω−B) separates i,j, and zero otherwise. On any h-block B, a transposed copy takes value 1−δᵢⱼ(B). Indeed a split transposition produces a Johnson neighbor, which is not an h-block. Likewise a copy moved by a three-cycle on i,j,l takes value 1−(δᵢⱼ+δᵢₗ+δⱼₗ)/2 on h: every nonconstant membership pattern on those three sites produces a Johnson neighbor. Thus for z of star sum λ in L₃(h), there are integer edge weights q such that on h

    z(B) = λ − Q(B)/2,        Q(B) = Σ_{i∈B,j∉B} qᵢⱼ.

Averaging any polynomial in site indicators of degree at most k−1 over h gives its average over all k-sets, by linearity and the Steiner counts for every proper subset. In particular if z vanishes on h, averaging (2λ−Q)² of degree at most four shows Q=2λ on all balanced cuts.

Exchanging a,b on either side of such a cut implies that q_ax−q_bx is independent of x outside a,b: the sum of these differences over any k−1 of the remaining 2k−2 sites is half their total, so compare two such subsets differing by a single site. Fix a reference site o; let b_a=q_ax−q_ox for a≠o. By symmetry q_oa−b_a=C is independent of a. Put a_o=C/2 and a_i=b_i+C/2 elsewhere. Then qᵢⱼ=a_i+a_j, with all a_i integers or all half-integers. Consequently Σa_i is integral, and 2λ=k Σa_i.

Sharpness for signed weights: choose k+1 coefficients a_i equal to 1/2 and k−1 equal to −1/2. Then qᵢⱼ=a_i+a_j is integral and its edges of odd weight form two odd-sized cliques. Each odd clique is a sum of triangles modulo 2 (fix one vertex and take all triangles through it). Use one three-cycle per triangle, then use transpositions with integer coefficients to correct the remaining even edge weights. Adjust the coefficient of h itself so the coefficient sum is k/2. This gives the claimed vanishing weight with λ=k/2, not necessarily binary.
