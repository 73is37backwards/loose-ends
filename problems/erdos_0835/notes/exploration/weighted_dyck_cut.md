# Global weighted cut criterion on Dyck data; predecessor encoding

Research note for Erdős #835. Exact equivalences, not existence, nonexistence or a novelty claim. Fix k≥2 with p=k+1 prime, N=binom(2k,k), M=N/p. Let D be the Catalan family of k-subsets A of [2k] with a_i≤2i−1 in increasing order. Identify A with the length-2k Dyck path whose opens are the elements of A. By reflection |D|=M. Write B≥A if B has at least as many opens in every prefix.

## 1. Signed extension

An arbitrary p-labeling of the M Dyck sets (not necessarily proper) extends uniquely to integer vectors y(B) indexed by ALL k-sets, with sum of entries one at each block and with the sum of vectors on each (k−1)-star equal to the all-ones vector. No choices or binary assumptions on the other blocks are necessary.

This follows from the one-step signed proof of [odd-tail gluing](odd_tail_gluing.md), not the conflict-free part: in a node with ballot prefix A of length d (meaning d chosen sites in A), let s=k−d, P=[2d+1] minus A, U=[2k] minus [2d+1]. The labeled links through x∈P are the children A+x. Two children agree on every common block because A+x+y is their shared child if s≥2. At s=1 each known singleton through P is already prescribed and the remaining singleton is forced by the one star equation. At larger s, all internal star sums for a given color are prescribed by subtracting known contributions from 1. The square incidence on s-sets in U, |U|=2s−1, is invertible: summing zero facet equations gives zero extension sums at lower ranks, and inclusion-exclusion over U minus B recovers each y(B)=0 for homogeneous right side. For the actual system, double counting the residual demands through T⊆U of size s−h gives the integer extension sum binom(k+h,h)/p minus the sum of known color entries above T. Indeed the full facet count divided by h equals that binomial quotient, an integer since 1≤h≤k<p. Inclusion-exclusion again gives integral values. The sum over p colors equals 1 by the same uniqueness. At the root this is the desired extension. For k=2, |D|=2, when the two input labels differ, completion is the familiar three colors on opposite edge pairs.

## 2. Positive triangular transform

Write V for the balanced space of real functions on k-sets with zero star sums. The same signed construction for zero star sums shows restriction to D is a linear isomorphism: prescribed data extend uniquely; the homogeneous procedure preserves integrality. For D-path A, consider all matchings that pair opens of A to later closes. At a close reached from height h there are h choices. Define g_A(B) as the average, over those matchings, of the product over pairs (a,b), a the open, of (1_{a in B}−1_{b in B}). Each matching function is balanced by cancellation of the two ways to finish a transversal. Also g_A(A)=1 and g_A(B)=0 unless B≤A. Thus these functions are a triangular basis of V.

For clarity they are orthogonal with the unweighted Euclidean inner product. The operator Ω_j, sum of all transpositions of sites in the first j positions acting on functions, has g_A as eigenvector. At this prefix write h for its path height and d=(j−h)/2 for its completed pairs. Swapping the two sites of a completed pair acts by −1. The sum of interchanges of its two sites with a third site acts as identity, by the alternating-difference product (or directly expanding the two terms). Swaps of any two unmatched opens in the prefix preserve the sum after averaging, since their partners are both later than j. Counting pairs gives eigenvalue binom(h,2)−d+dh+d(d−1), strictly increasing in nonnegative h at fixed j. Here for two completed pairs there are four cross swaps, acting in total as twice the identity. Two paths differing at j are therefore orthogonal.

Use A₀=[k], the maximal path. Let n_A=||g_A||². Then n_{A₀}=p because g_{A₀}(B)=(−1)^r/binom(k,r) at distance r from A₀, and there are binom(k,r)^2 such blocks. Every path is reached by successive valid swaps of a peak 10 to a valley 01. If A' is obtained by such a swap at i,i+1, let L be the peak height (≥2), let S denote the swap, and put t=1/L. S commutes with every Ω_j except Ω_i, so Sg_A lies in the span of g_A,g_{A'}. Evaluating at A,A' gives
    Sg_A=−t g_A+(1−t²)g_{A'},    Sg_{A'}=g_A+t g_{A'}.
Indeed g_A(A')=−1/L since that immediate pair must be matched. The second formula follows by S²=1. Hence n_{A'}=n_A/(1−t²). Equivalently n_A is the product over closes of (h+1)/h, where h is height just before that close.

For f∈V write f=Σ_A w_A(f)g_A. From the last identities
    w_{A₀}(f)=f(A₀),    w_{A'}(f)=w_A(Sf)+w_A(f)/L.
As linear forms on the input entries f(B) for B∈D, each w_A is positive on precisely the B≥A and zero elsewhere. Inductively, for B≥A its swap is ballot and ≥A', and any B≥A' not ≥A must have a valley at the swapped positions and its swap dominates A. In particular the minimum alternating path has strictly positive coefficients on all D. This is a direct constructive formula independent of any outside basis-positivity theorem.

## 3. A single global weighted cut

Define H=Σ_A n_A w_A w_Aᵀ, viewing w_A as a column of coefficients on the M Dyck sets. This is positive definite with strictly positive entries. It is integral: if Z is the extension matrix for zero star sums from D, then H=ZᵀZ by orthogonality and Z is integral by §1. Equivalently H is inverse to the principal D by D submatrix of the orthogonal projection onto V, since restriction of Z is identity and the projection is ZH^{-1}Zᵀ. The projection entry at distance d is (−1)^d/[p binom(k,d)]: the column at A₀ obtained from g_{A₀}/p reproduces evaluation there, and permute the sites.

Assign colors on D with unit vectors b_B. Apply the triangular transform to b_B−1/p (the last term means the constant vector), and put
    Cut = Σ_{B<C in D, b_B≠b_C} H_{BC}.
For the global signed extension y the exact identity is
    Σ_{all X,c} y_c(X)(y_c(X)−1)
       = Σ_A n_A ||w_A(b−1/p)||² − kM
       = k(Σ_{B,C}H_{BC}/p−M) − 2 Cut.
This uses orthogonality to constants of the centered signed extensions, and the dot product of two centered label vectors is 1_{same label}−1/p. Every summand on the left is a nonnegative integer even for negative values. Consequently Cut is bounded above by k(ΣH/p−M)/2 for EVERY labeling, and attaining this one number is necessary and sufficient for a genuine solution. There are no additional intermediate extension conditions. This is a weighted maximum p-cut problem on exactly M freely chosen labels. It does not imply a practical algorithm at k=16 (35,357,670 input labels and a dense conceptual H); use the triangular transform instead of storing H.

## 4. Scope of this edition

The restricted automaton experiments are not part of the checked reduction below.

## 5. Exact controls

The standard-library code in [the exact control script](../../scripts/check_weighted_dyck_cut.py) computes H by the indicated recurrence and verifies its projection inverse. At k=2 the optimal same-color off-diagonal cost is 0, as required. At k=4 the exact minimum is 100 (206 unlabeled optimal partitions), while 96 is required; the minimum squared integrality defect is 8. Among the 68 proper Dyck partitions up to labels, 28 achieve cost 100 but none attains 96: properness on just the Dyck data does not suffice.

For k=6, a different control finds all single-class restrictions and tests their H-overlaps. A class folds by complement and a fixed point to S(4,5,11); deriving at two more fixed points gives S(2,3,9). Every such triple system is affine up to relabeling: each line has two disjoint lines (by counting incidences with the line), and they partition its complement since each outside point lies on exactly one line missing the original. This gives four parallel classes, two give a 3×3 grid, and the other six lines are all six permutation transversals. So the affine plane may be fixed. The normalized exact cover has 271 search nodes and six lifts; all are in one 5,040-element orbit on the 12 sites. For a fixed orbit representative, 144 other profiles have zero H-overlap. Among these the pairwise intersections are 12 (6,336 pairs) or 36 (3,960 pairs), never 0. No three disjoint classes are possible at this control. This is not a new exclusion of k=6.

## 6. Greedy prediction, exact counting and a bounded search

This is a compression statement, not an assertion that greedy prediction without corrections will succeed. Scan D in a fixed linear extension from larger to smaller paths (e.g. lexicographic on increasing site lists, smallest list first). In the triangular formula w_A the coefficient at A itself is 1, all others are earlier. At a given A, among all p potential labels choose the one minimizing ||w_A(b−1/p)||² given the already decoded earlier labels. Break a tie by the smallest numerical label. In an encoding of an actual solution we use its actual earlier labels, correcting guesses as soon as necessary. If a guess is wrong then the true residual vector r and the guessed residual r' differ by two distinct unit labels, so
    √2=||r−r'||≤||r||+||r'||≤2||r||.
Therefore ||r||²≥1/2, including ties. One needs just an exceptional-position set and, at each exception, one of the p−1 labels other than the deterministic guess. There is no assumed independence.

Fix ANY true labeled coloring and put f(B)=e_{c(B)}−1/p, the same centered vector as before. Let π be a uniform permutation of the 2k sites and f_π(B)=f(πB). The matrix of dot products averaged over π depends only on distance d, say Γ_d. Diagonal Γ_0=k/p. For a fixed B and star center R with a=|B minus R|, the star equations give
    a Γ_{a−1}+(p−a)Γ_a=0,  1≤a≤k.
Thus Γ_d=(k/p)(−1)^d/binom(k,d), exactly k times the top orthogonal projection from §3. Since w_A(f)=⟨g_A,f⟩/n_A, coordinate by coordinate,
    E_π ||w_A(f_π)||² = g_Aᵀ Γ g_A/n_A² = k/n_A.
Consequently after some relabeling of the sites every solution is encoded with at most
    L = min(M, floor(2k Σ_{A∈D} 1/n_A))
exceptions. One may sharpen this to floor(Σ_A min(1,2k/n_A)); the simpler L suffices. The sum without the minimum is an exact rational dynamic program over heights: start with weight 1 at height 0, each up-step has weight 1 and a down-step from h>0 has weight h/(h+1); forbid negative heights and end at 0 after 2k steps.

For R=ceil(k^{2/3}), paths below height R have n_A≥(1+1/R)^k≥exp(k/(R+1)). The number reaching R is bounded by the unrestricted length-2k bridges from 0 to 0 hitting R, which by reflection at first hit equal binom(2k,k−R). Their fraction among Dyck paths is at most
    p ∏_{i=0}^{R−1} (k−i)/(k+i+1) ≤ p exp(−R²/(k+R)).
Hence L/M ≤ 2k [exp(−k/(R+1)) + p exp(−R²/(k+R))] = exp(−Ω(k^{1/3})).
In particular the number of named-color solutions on labeled sites is at most
    (2k)! Σ_{j=0}^L binom(M,j) (p−1)^j = 2^{O(M exp(−c k^{1/3}))}
for some absolute c>0. Here use the standard binomial bound (eM/j)^j for j≥1 and the trivial 1 at j=0. Polynomial prefactors in k and logarithms are absorbed by decreasing c; the factorial contributes O(k log k) bits, negligible since M grows exponentially. For existence testing one can omit the factorial: every genuine solution has at least one favorable site ordering, and existence is invariant under relabeling. Enumerate these correction lists in one order, decode sequentially, and apply §3. Each verification and the precomputation require at most polynomial time in M and k: the triangular recurrence has O(k²) adjacent swaps along a path with denominators ≤k per swap, hence polynomial bit lengths (the path product formula for n_A has the same property). One may instead explicitly solve the rational incidence system and check all stars, also polynomial since N=pM. Even retaining the factorial for labeled generation does not spoil the stated asymptotics. This beats the exponent of brute force on M free labels, not necessarily every other conceivable algorithm.

At k=16, M=35,357,670; the simple L is 7,942,360. A correction still costs a position plus a nonpredicted label, and the budget is an upper bound, not a practical search plan. No large search was started. At k=2,4,6 the raw budgets capped by M are 2,14,103; the independent exact controls in §5 are stronger. A construction test, not included in this edition (see §4), failed for all remaining k. The unresolved step is an actual method of choosing the exceptions or excluding all such correction lists. No solution of #835 is implied.

Replay with `python3 ../../scripts/check_weighted_dyck_cut.py` from this directory. The $k=2$ control attains zero defect, whereas the $k=4$ control does not; the script also reproduces the $k=16$ prediction bound.
