# Proof of the eventual-uniformity result

The source is Lamaison–Sun–Zhou, *Uniform Turán densities of tight cycles in hypergraphs* ([arXiv:2612.14943v1](https://arxiv.org/abs/2612.14943v1), Problem 7.1). They ask whether, for every integer $k\ge5$ and every $\ell\ge k+2$ not divisible by $k$,

$$
\pi_{k-2}(C_\ell^{(k)})=\delta_k,\qquad
\delta_k=\frac{(k-1)^{k-1}}{k^k}.
$$

We prove this for $k\ge2^{61440}$. All lengths in that range are included, without a coprimality assumption. The threshold is deliberately conservative; the smaller uniformities are not all covered; Section 10 gives much smaller thresholds in several ranges.

The original theorem has a length threshold depending on $k$. The advance is to reach the *shortest* admissible lengths simultaneously. Three published implications in the original article are used: Theorem 2.2 and Lemma 2.6 (weighted-palette characterization), Lemma 3.1 (lower bound), and Corollary 2.5 (homomorphism closure). The new finite construction and weighted-palette upper bound are proved below and in Lean without these premises. Section 9 describes the exact effective parameters; the intervening proof explains the same argument using asymptotic estimates where convenient.

## 1. Reduction to a weighted finite problem

The density in the statement is not the ordinary Turán density. If $G$ is a $(k-2)$-uniform hypergraph on the vertex set of a $k$-uniform hypergraph $H$, let $\mathcal{Q}_k(G)$ consist of its $k$-vertex complete $(k-2)$-uniform subhypergraphs, viewed as $k$-sets. The uniform density condition at density $d$ and error $\eta$ is

$$
|E(H)\cap\mathcal{Q}_k(G)|\ge d|\mathcal{Q}_k(G)|-\eta |V(H)|^k
$$

for every such $G$. Section 1.2 of the source defines $\pi_{k-2}(F)$ as the supremum of $d\in[0,1]$ for which, for every $\eta>0$ and every size bound, an $F$-free hypergraph $H$ satisfying this condition exists above that size bound. The palette theorem used to characterize this density originates with Lin–Sun–Wang–Zhou ([arXiv:2605.15105v1](https://arxiv.org/abs/2605.15105v1), Theorem 1.4).

Use the notation of the source's Sections 2.1–2.2. The vertices of $C_n^{(k)}$ are $v_i$, indexed modulo $n$, and its edges are the windows $e_i=\{v_i,\ldots,v_{i+k-1}\}$. An order of all vertices orders the vertices of each edge and hence labels its $k$ faces of size $k-1$ by the rank of the omitted vertex. A palette is a finite nonempty color set $C$ and a set $T\subseteq C^k$ of allowed tuples. The aim is to assign a tuple in $T$ to each edge, using the same color on any shared face.

For $n\ge k+2$, the only distinct edges sharing a $(k-1)$-face are consecutive windows. Indeed, their complements are cyclic intervals of length $n-k\ge2$; the union of two such intervals of size exactly $n-k+1$ is possible only for a unit cyclic shift. Thus it suffices to check color agreement between consecutive windows.

Write $a_i\to b_i$ for the ranks of $v_i$ in $e_i$ and of $v_{i+k}$ in $e_{i+1}$, respectively. A sequence of these rank pairs from an actual vertex order is called a rank word. Color agreement requires the $a_i$-th coordinate of the tuple in $e_i$ to equal the $b_i$-th coordinate of the tuple in $e_{i+1}$. If $a_i=b_i$, call the transition diagonal. A sequence of at most $k$ consecutive diagonal transitions uses distinct ranks: a diagonal replacement preserves all other ranks, and the incoming vertex does not leave for the next $k-1$ steps.

Let $w:C\to[0,1]$ have sum one. For a tuple set $U$, let $\mu(U)=\sum_{t\in U}\prod_i w(t_i)$, its product mass. Let $\mu_{i=c}(U)$ be the mass with coordinate $i$ fixed at $c$, computed using all the other weights (without the factor $w(c)$); this definition makes sense even for zero weights. For nonempty sets of coordinates, projection mass means product mass in just those coordinates.

It suffices to prove

> If the palette does not admit a coloring of $C_n^{(k)}$, then $\mu(T)\le\delta_k$ for all weights.

The published characterization then gives the upper bound, and the published lower bound gives equality when $k\nmid n$. By the published homomorphism closure, adding a nonnegative multiple of $k$ to a solved length gives another solved length of the same nonzero residue. The minimal admissible lengths are $n=k+r$, $2\le r<k$, and $n=2k+1$ for residue one. Note in particular why $k+1$ is not one of the requested lengths.

Suppose, toward a contradiction, that a noncolorable palette has mass larger than $\delta_k$. Choose maximizing weights in the finite-dimensional probability simplex, whose maximum exists by continuity. Discard all tuples having a zero-weight coordinate. This preserves the maximizing mass and noncolorability. For any color occurring in a remaining tuple, its weight is positive, and the derivative of the mass at a constrained maximum gives

$$
p=\mu(T)>\delta_k>\frac1{ek},\qquad
\sum_{i=1}^{k}\mu_{i=c}(T)=kp.\tag{1}
$$

The latter equality follows by differentiating in any direction between positive-weight colors, so all their partial derivatives are equal. Their weighted sum is $kp$ by homogeneity.

## 2. A core that joins along diagonal runs

Fix a word of $h=R_0+2$ distinct coordinates. A tuple is good for that word if following its diagonal transitions reaches a subset of $T$ of mass greater than $p/2$, where staying at the same tuple is allowed. Assume $(2/3)^{R_0}<p/2$.

The mass of the bad starting tuples is at most $3^{-R_0}$, even after fixing *any* coordinate $s$ to *any* color $c$. To see this, choose a coordinate $i\ne s$ among the first two positions of the word and $R_0$ later coordinates distinct from $s$. If a bad starting tuple $x$ has $x_i=z$, then for each selected later coordinate $b$, let $N_b(z)$ be the projection to $b$ of tuples of $T$ having $i$-th coordinate $z$. Every tuple of $T$ with $b$-th color in $N_b(z)$ is reachable: stay until $i$, move to a witnessing tuple, stay until $b$, then move to the target. Consequently the complement of the reachable set in $T$ has mass at least $p/2$ and is contained in the product of the complement color sets for the selected coordinates. Hence

$$
\prod_b(1-w(N_b(z)))\ge p/2.
$$

By arithmetic–geometric mean, $\prod_b w(N_b(z))\le3^{-R_0}$. The bad starting tuple lies in this product of the $N_b(z)$. None of these coordinates or the pivot $i$ equals $s$. Integrating over the pivot color proves the same bound on the conditioned mass. This argument uses ambient product mass, not an independence assumption inside $T$.

For every diagonal run of length at least $L=2h$, use its first $h$ and its last $h$ coordinates, in reverse order for the latter. Good starting and ending tuples reach two subsets of $T$, each of mass greater than $p/2$, so they reach a common tuple. They can thus be joined across the run; in the middle stay at the common tuple. When a word has each coordinate at most twice rather than having all distinct, a run of length at least $4h$ has the requisite $h$ distinct coordinates in each of its first and last $2h$ positions. All the skipped transitions can be traversed without changing tuples.

We will prescribe a finite family of rank words independently of the weights and tuple set. Take a core $\mathcal K\subseteq T$ by imposing all the associated good conditions, including their rank reflections. If there are $Q$ conditions, the union bound gives, for every $i,c$,

$$
\mu_{i=c}(T\setminus\mathcal K)\le \varepsilon:=Q3^{-R_0},
\qquad q:=\mu(\mathcal K)\ge p-\varepsilon.\tag{2}
$$

We will make $k\varepsilon$ small. Each long prescribed diagonal run joins any two core tuples, though the intermediate tuples may be anywhere in $T$. Denote the singleton projection of the core to coordinate $i$ by $C_i$.

## 3. The coprime minimum lengths

The coprime part works already for $k\ge1321$. This includes $n=2k+1$, where $r=k+1$ is coprime to $k$. Let $n=k+r$, $2\le r<k$ or $r=k+1$, and let $h_0=k^{-1}\pmod n$. Put

$$
D_0=\{a h_0\bmod n:1\le a<r\},\qquad
f(s)=s-|D_0\cap[1,s-1]|\quad(1\le s<n).
$$

The elements of $D_0$ belong to $[1,n-2]$, it has size $r-1$, and it is invariant under $d\mapsto n-1-d$. The latter follows from $r h_0\equiv-1\pmod n$. It has no consecutive residues: multiplying consecutive elements by $k$ would give $a$ and $a+k$, for $1\le a<r$, which cannot both be in $[1,r-1]$ in the two allowed ranges of $r$. Thus $f$ increases from $1$ to $k$ in steps zero or one and takes every value at most twice.

Use the cyclic chain order of the physical vertices $v_{tk\bmod n}$, $0\le t<n$. The rank permutation

$$
P_t=\begin{cases}s-t&t<s,\\t+1&t\ge s\end{cases}
$$

reverses an initial block. It gives exactly two possible unequal arrows, $1\to f(s)$ at physical index $(s-1)k\bmod n$, and $k\to f(s)$ at index $r$. All others are diagonal with ranks $f(x)$ for $x\ne s$, $1\le x<n$, once per index $x$.

Here is the rank count. The two changing vertices are neighbors on the cyclic chain. The $r-1$ other vertices excluded from the overlap have chain offsets $\{-a h_0:1\le a<r\}=1+D_0$. For a diagonal transition between consecutive numerical ranks with smaller rank $x$, these omitted lower ranks number $|D_0\cap[1,x-1]|$; for the increasing block use the symmetry of $D_0$. At the end of the reversed block the entering rank $s+1$ loses the removed rank $1$ and exactly the corresponding omitted lower ranks, giving $f(s)$; at the cyclic wrap, the entering rank $s$ loses $|D_0\cap[1,s-1]|$ ranks, again giving $f(s)$. The outgoing extreme ranks are respectively $1,k$.

For $2\le j<k$ choose a preimage $s$ with $f(s)=j$. Write $U_j$ for the diagonal run from the arrow $1\to j$ to $k\to j$, and $V_j$ for the other run. The choice can ensure $k\in V_j$: for $r<k$ the diagonal $k$ occurs at physical index $2r$. If the first arrow occurs at $r+u\in(r,2r]$, then $sk\equiv u\pmod n$; if $u=r$ we would have $j=k$, and otherwise $s\in D_0$, so replacing $s$ by $s+1$ keeps $j$ and moves the arrow to index $u<r$. For $r=k+1$, $D_0$ is the family of odd residues and $f(s)=\lceil s/2\rceil$; the diagonal $k$ at physical index $r+1$ immediately follows the last arrow, so lies in $V_j$.

The monotone chain rank $P_t=t+1$, reflected, yields a single unequal arrow $1\to k$ and all diagonal ranks $f(x)$ reflected. Its diagonal word $W$ covers every coordinate, with each occurring at most twice. The suffix after the specified diagonal $1$ and the prefix before the specified diagonal $k$ each have $k-1$ positions (the two specified occurrences are the reflected transitions at physical indices $2r\bmod n$ and $0$). Choose an occurrence of diagonal $2$; at least one of the two remaining sides has length at least $(n-2)/2$.

We also need one rank word with unequal arrows in cyclic order $k\to2,1\to k,k-1\to1$, with only diagonal transitions between them. For $r<k$, take chain ranks $P_0=n$, $P_1=2$, $P_t=t+1$ for $2\le t\le n-2$, and $P_{n-1}=1$. The three unequal arrows occur at physical indices $0,r,2r$ respectively. For example, the rank $1$ at physical index $r$ stays outside the omitted set when the transition at $0$ enters rank $2$; the rank $n$ at physical index $0$ stays outside the omitted set for the transition at $2r$, whose outgoing rank is $k-1$. All remaining transitions replace adjacent absolute ranks. For residue one use the explicit order of LSZ Lemma 5.10: list vertices in increasing order as $v_0,v_{k+1}$, the pairs $v_j,v_{k+j}$ for $j=k-1,\ldots,2$, then $v_1,v_k,v_{2k}$. Its three unequal arrows at $0,1,2k$ are $1\to k,k-1\to1,k\to2$. The other transitions are diagonal: their ranks at indices $2\le i<k$ are $k+1-i$, at $k,k+1$ are $k,1$, and at $k+2\le i<2k$ are $2k+1-i$. This count is independent of parity, so the order is also valid for odd $k$. This particular order is credited to LSZ, not a new local witness.

Take $R_0=\lceil k/60\rceil$, $h=R_0+2$. Call $j$ good when both runs $U_j,V_j$ have length at least $4h$. The arrow positions are distinct for distinct targets, so there are at most $8h$ nongood targets among $2,\ldots,k-1$. Let the number of good targets be $g\ge(21/25)k$. Include their runs, $W$, its indicated suffix and prefix, and the chosen long side of diagonal $2$ in the core extraction. The family has size at most $2k$ before reflections and prefix/suffix tests, so $Q\le8k$. For $k\ge1321$,

$$
(2/3)^{R_0}\le1/(6k),\quad
k\varepsilon=8k^2\,3^{-R_0}<1/1000,\quad q>.365/k.
$$

For the first two inequalities use $R_0\ge23$, $k\le60R_0$; the resulting products $360R_0(2/3)^{R_0}$ and $28800R_0^2 3^{-R_0}$ decrease from their values at $23$. The third follows from (2) and $1/e>.366$.

The single-arrow word implies $C_1\cap C_k=\varnothing$; the two-arrow words for good $j$ imply each $C_j$ avoids at least one of $C_1,C_k$. Reflect ranks if needed to make $A=C_k$ have mass $a\le x=w(X)$, where $X=C_1$. Set $B=C\setminus A$, $b=w(B)=1-a$. Every good $C_j$ must avoid $A$. Otherwise $C_j$ avoids $X$, and every other good projection has mass at most $b$, because $x\ge a$. Then $q\le ax(1-x)b^{g-1}\le1/(4g)<.365/k$, a contradiction. Thus $q\le ab^{g+1}$. Write $t=ka$. The bound on $q$ and $g\ge.84k$ force $.6<t<3$ (use $(1-a)^g\le e^{-.84t}$). Set $s=k-2-g\le.16k$. For $c\in A$, the conditional core contributions in the first and all good coordinates are zero, while each of the $s$ others is at most $a b^{g+1}$. From (1)–(2) and the inequality

$$
b^g/2+s a b^{g+1}\le(.5+.16t)e^{-.84t}<.365,
$$
we obtain $\mu_{k=c}(\mathcal K)>b^g/2$. The inequality on the right follows by monotonicity on $[.6,3]$; the exact estimates are in the arithmetic modules. Restricting to any single nonfinal projection in this fiber leaves at least $g$ of the $g+1$ coordinates restricted to $B$. Hence each such projection has mass above $1/2$.

These fibers establish exact separation. If $t'\in T$, $t'_k=y\in A$, and $t'_j=z\in A$ for $2\le j<k$, choose core tuples $u$ with $u_k=z$ and $v$ with $v_k=y$, satisfying $u_j=v_1$; the two projections of mass greater than $1/2$ intersect. Use the two-arrow word with target $j$. Move $v\to u$ at $1\to j$, $u\to t'$ at $k\to j$, and $t'\to v$ at diagonal $k$ on $V_j$. Stay at the current tuple at all other arrows. For $j=1$ use the single-arrow word: move $t'\to u$ at $1\to k$ with $u_k=t'_1$, join $u$ to a core tuple $v$ with $v_k=t'_k$ along the prefix before diagonal $k$, and move $v\to t'$ there. These colorings contradict the hypothesis. Thus all tuples with last color in $A$ belong to $T^*=B^{k-1}\times A$.

We charge exterior tuples to missing tuples in this product. Let $D=B\setminus X$, $E=B\setminus C_2$, of masses $d,e$. If an exterior tuple has both first and last colors in $X$, use the arrow $1\to k$ to move a core tuple $u$ to it, then use diagonal $1$ to move to a core tuple $v$, and join $v$ back to $u$ along the long suffix. Therefore exterior tuples have first or last color in $D$, or else have last color in $X$ and first color in $A$. In the latter case their second color cannot be in $C_2$: use the arrow $1\to k$, the chosen diagonal $2$, and the longer diagonal side to join the two matching core tuples, choosing the direction according to whether the long side is the prefix or suffix. Nor can that second color be in $A$. Indeed, use the three-arrow word: choose $u$ with last color equal to the second color of the exterior tuple, and $v$ with last color equal to its first color, with $v_{k-1}=u_1$; the projections have mass greater than $1/2$. Move $u\to t'$ at $k\to2$, $t'\to v$ at $1\to k$, and $v\to u$ at $k-1\to1$. Thus the second color belongs to $E$.

The core avoids $D$ in the first and last coordinates and $E$ in the second. By (2), exterior mass is at most $(2d+e)\varepsilon$. In $T^*$, the missing mass with first color in $D$ is at least $d(P-\varepsilon)$, where $P=ab^{k-2}$; with second color in $E$ it is at least $e(P-\varepsilon)$. Their union has mass at least their average. Since $.6<ka<3$, Bernoulli's inequality with $Q'=\lceil k/6\rceil$ gives $b^{Q'}\ge1-3Q'/k>.49$, hence $kP>.6(.49)^6>.008>5k\varepsilon$. Consequently the missing mass pays for all exterior mass. This yields $p\le\mu(T^*)=ab^{k-1}\le\delta_k$, the desired contradiction. The last inequality follows by maximizing the function $a(1-a)^{k-1}$ on $[0,1]$.

The coprime construction and these estimates are formalized in the `CC*`, `GC*`, `TC*` modules; the exact coprime minimum-length upper bound is `LSZTightCycles.GeneralCycle.fs_coprime_minimal_palette_bound` in the transfer module.

## 4. Noncoprime lengths: two overlap conditions suffice

For the rest of the proof suppose $n=k+r$, $2\le r<k$, and $d=\gcd(k,r)>1$. Write

$$
k=dK,\qquad n=dN,\qquad 2\le K<N<2K,\qquad\gcd(K,N)=1.
$$

In particular $r\le k-2$. In contrast to the coprime argument, we do not first require $C_1\cap C_k=\varnothing$. It suffices to show that, for all but a small fraction of ordered pairs $(j,u)$, the two overlaps

$$
C_k\cap C_j\ne\varnothing,\qquad C_1\cap C_u\ne\varnothing\tag{3}
$$

would yield a coloring. This lets the two extreme ranks be handled by separate groups of chains.

For the qualitative argument set $R_0=\lceil(\log k)^2\rceil$, $h=R_0+2$, $L=2h$. The family of orders below will be polynomial in $k$, so (2) gives $\varepsilon=k^{-\omega(1)}$: for every fixed positive exponent the loss is smaller than the corresponding negative power of $k$, for sufficiently large $k$. The finite proof uses dyadic choices specified in Section 9.

Construct three classes of ranks as follows. In the graph on the $k$ coordinates, join two distinct ranks if the corresponding two-coordinate projection of the core has mass at most $.9$. A matching of $m$ such edges forces $q\le .9^m$, since these coordinate sets are disjoint in the ambient product. As $q>.365/k$ eventually, a maximal matching has $O(\log k)$ edges. Its endpoints meet every bad pair. Add the $O(\log k)$ ranks whose singleton projections themselves have mass at most $.9$, obtaining a set $S$ of size $O(\log k)$.

Take $\rho=k^{-1/12}$ and define $G=\{i\notin S:w(C_i)>1-\rho/2\}$. The same product-mass argument bounds the number of ranks with singleton mass at most $1-\rho/2$ by $O(\rho^{-1}\log k)$, hence $|[k]\setminus G|=O(k^{1/12}\log k)$. Call a rank tiny if its singleton mass is at most $\rho$. There are at most twelve tiny ranks, since thirteen such restrictions imply $q\le \rho^{13}<.365/k$ eventually.

There are now two ways to realize unequal arrows in a rank word.

* If both endpoints avoid $S$, an arbitrarily long chain of such changes can be realized using the core, provided it has an initial and a terminal singleton requirement. Split the word at its long diagonal runs; within each remaining stretch, keep a core tuple across the short diagonal runs. For two consecutive unequal arrows separated by fewer than $L<k$ diagonals, the tuple between them has its incoming and outgoing requirements in distinct coordinates: the incoming vertex persists and cannot be the outgoing one. Their two-coordinate relation has product mass greater than $.9$. If the set of attainable incoming colors has mass greater than $.8$, the complement of the possible outgoing set has mass less than $.1/.8=.125$; otherwise their Cartesian product would miss too much of the relation. Begin with a singleton projection of mass above $.9$ and end by intersecting with another such projection. Backtracking chooses a tuple at each step. This works independently of the length of the stretch.
* If an arrow has one rank in $G$ and the other is not tiny, its endpoints have intersecting singleton projections because the masses sum to more than one. The same holds for the two designated arrows $k\to j$ and $1\to u$ under (3). When such an arrow has long diagonal runs on both sides, choose its endpoint core tuples independently of other constraints and join them through the core property.

The constructions in Sections 5 and 6 supply a family of actual cyclic orders, independent of the palette and its core. For all but $o(k^2)$ pairs $(j,u)$, an order in the family has at least one designated isolated arrow, and every unequal arrow is either between two ranks outside $S$, or isolated on both sides with one of the compatible endpoint relations above. It follows that (3) implies a coloring: split into paths at the long diagonal runs, realize the isolated arrows and ordinary paths, then join the chosen endpoints along the long runs. In particular no circular fixed-point assertion about a chain of relations is needed.

## 5. Realizing the two targets for small divisors

Suppose first $2\le d<k^{1/3}$, so $K>k^{2/3}$. A chain consists of the $N$ vertices obtained by repeatedly adding $k$ modulo $n$. There are $d$ disjoint chains. Their key balance property is that a consecutive segment $F$ of any chain meets each window in either the floor or the ceiling of $(K/N)|F|$. To prove it, compress the chain to the residues modulo $N$. A window contains $K$ consecutive residues, and successive chain vertices advance by $K$. Membership in an interval of length $K$ is a difference of two successive floor functions under this rotation. The sum telescopes. In particular segment counts differ by at most one between any two windows; complete chains always contribute exactly $K$.

Let $M=\lceil k^{1/3}\rceil$. Pick two distinct chains $H,B'$ with physical anchors $a,b'$. Choose lengths $\alpha,\beta,\gamma,\zeta\in[M,2M]$. Split two special pieces from each chain as follows:

* $H^+$ consists of $v_{a+tk}$ for $-\alpha+1\le t\le0$, in increasing order of $t$. Place it above everything else.
* $H^0$ consists of $v_{a+tk}$ for $1\le t\le\beta$, in increasing order. It will be inserted in an interior gap.
* $B^-$ consists of $v_{b'+tk}$ for $-\gamma+1\le t\le0$, in decreasing order. Place it below everything else.
* $B^0$ consists of $v_{b'+tk}$ for $1\le t\le\zeta$, in decreasing order. It will be inserted in another interior gap.

The changes at $a,b'$ leave respectively the global maximum and global minimum and enter the inner extreme of $H^0,B^0$. Choose the anchors and lengths so that the six seam positions

$$
a-\alpha k,\ a,\ a+\beta k,\quad
b'-\gamma k,\ b',\ b'+\zeta k
$$

are at pairwise cyclic distance greater than $2L$. Also choose $\alpha,\gamma$ so that the ranks at the inner boundaries of the two outer pieces avoid $S$ in every window. The segment balance gives these boundary ranks as $(K/N)\alpha$ and $(K/N)\gamma$ up to an absolute error (or their reflected ranks); their slopes exceed $1/2$. Thus each forbidden rank excludes only a bounded number of possible lengths. Every already fixed physical position excludes at most $4L+1$ lengths from a chain since different lengths in this interval give different seam positions. These exclusions cost $O(|S|+L)=o(M)$ choices, so the lengths can be selected successively. Anchors on different chains can likewise be placed away from the finitely many prohibited physical positions.

Split the unused part of $H$ into two consecutive pieces $F_1,F_2$, with the first of length $z\in[N/4,N/2]$. Call the unused part of $B'$ the piece $F_{B'}$. In the interior, begin with the filler order

$$
F_1,\ F_{B'},\ \text{the other }d-2\text{ full chains},\ F_2.
$$

Within each piece use increasing forward chain order. At a fixed boundary of these pieces the rank in any window is of the form $(K/N)z+c+O(1)$: the partial fixed pieces contribute bounded errors and complete chains contribute exactly $K$. The constant $c$ depends on special lengths, the number of complete earlier chains, and on which of $H^0,B^0$ have been inserted earlier (four possibilities). This also holds for both coordinates of a transition at a seam, up to an additional constant for the changing vertex. Choose $z$ so that all potential ranks at these filler boundaries avoid $S$ and the new physical seam avoids the previous ones. Only $O(d|S|+L)=o(N)$ choices are excluded. For each of the remaining full chains choose its first allowed phase with its sole physical wrap at distance greater than $2L$ from all already fixed seams. The number of excluded phases is $O(dL)=o(N)$.

For $j<u$ insert $H^0$ before $B^0$, and otherwise insert $B^0$ before $H^0$. The insertion cut of $H^0$ is chosen so that the number of vertices below it in $e_{a+1}$ is exactly $j-1$. The cut of $B^0$ makes the rank of its entering maximum in $e_{b'+1}$ exactly $u$. This is possible by taking the first filler prefix of the required count in the corresponding window; counts rise by zero or one at each added vertex. The contributions from earlier special pieces depend only on which relative order is used and are $O(M)$. For any filler prefix the counts in two windows differ by at most a constant, since there are at most a fixed number of partial segments plus complete chains. Therefore if the targets stay at distance greater than a sufficiently large constant times $M$ from the ends and each other, both cuts exist and occur in the required relative order.

Exclude the choices where a cut is at an existing piece boundary (at most $O(d)$ per target). Every remaining cut is inside a unique piece. Its physical seam is the last included vertex. Within each relative order, the first-hit prefix map is injective as a function of its target, and distinct prefix cuts correspond to distinct physical seams. Thus proximity of a target seam to $O(d)$ fixed seams excludes $O(dL)$ values of that target, and for each first target proximity of the other seam excludes $O(L)$ values of the other target. These failures exclude $O(kdL+kL)$ ordered pairs.

The ranks on the two sides of an insertion seam, and on the corresponding new boundaries of the special pieces, are within an absolute error of

$$
j,\quad j+(K/N)\beta,\quad u,\quad u-(K/N)\zeta,
$$

respectively. This follows by comparing prefix counts with the target window; complete chains are unchanged, and the number of partial segments is bounded independently of $d$. Forbid the constant-size neighborhoods of these four ranks from meeting $S$. This excludes another $O(k|S|)$ ordered pairs.

We have now defined an actual order of every vertex. The only possible unequal arrows are at the specified seams: if a chain replacement is within one piece, two neighboring chain vertices are consecutive in its absolute order, so the transition is diagonal. All seams are physically isolated by more than $2L$. At the designated seams the arrows are exactly $k\to j$ and $1\to u$; all other seams have both ranks outside $S$. The total number of excluded pairs is bounded by

$$
O(kM+kdL+k|S|)=o(k^2).
$$

This proves the required small-divisor assertion. It also explains why the family can be fixed before extracting the core. Enumerate the two physical anchors, four special lengths, the filler split, and the two targets; the remaining phases and cuts are deterministic functions of these parameters, fixed by first admissible physical phase or first-hit prefix. The parameter choices that avoid $S$ select a member of this family, rather than modifying the family.

## 6. Realizing the two targets for large divisors

Suppose $d\ge k^{1/3}$; then $K\le k^{2/3}$. This includes the extreme case $K=2,N=3$, where each chain is very short. The construction must allow a number of simultaneous unequal arrows growing with $k$.

### 6.1. Blocks with simultaneous wrap arrows

Represent the physical vertices by $v_{qd+c}$ with row $q$ modulo $N$ and residue $0\le c<d$. The step $+k$ preserves $c$ and adds $K$ to $q$. For a group of $t$ residues, number its residues by $b=0,\ldots,t-1$ in physical order. Give rows levels $1,\ldots,N$ so that adding $K$ advances one level cyclically and row zero has level $N$. Within the group, order increasingly by level, and within each level decreasingly in $b$.

If the group is contiguous in the absolute order, all its compressed arrows are diagonal except for the wrap of each residue in row zero, where they are $Kt\to1$. Indeed, at a nonwrap step whose compressed quotient rank is $f$, the inflated rank on both sides is $(f-1)t+t-b$. At a wrap the outgoing maximum and incoming minimum in the group's window have ranks $Kt$ and $1$. Reflection gives $1\to Kt$.

The two quotient steps $N-1\to N$ and $N-2\to N-1$ have diagonal ranks $K$ and $K-1$. For the first, the incoming level $N$ was absent and all levels below $N-1$ are lower. For the second, level $N-1$ was absent but level $N$ is present: the physical row of level $N-2$ is followed in the same window by the row for level $N$, because $N-K<K$.

### 6.2. Split the extreme pieces and choose their size

Take even $t$. In one block $H$, split off its $3t/2$ largest absolute vertices, consisting of the whole level $N$ and the upper half of level $N-1$. Denote this piece by $H^+$, put it at the very top of the absolute order, and put the rest $H^0$ in the interior. Each of the $t$ row-zero wraps is now $k\to j$ if the minimum of $H^0$ is made to enter at rank $j$. For each residue there is exactly one further seam, in one of the two quotient steps just described. Its outer rank equals

$$
k-s,\qquad t/2\le s<3t/2.\tag{4}
$$

For $b<t/2$, the seam crosses $N-2\to N-1$ and $s=t+b$; for $b\ge t/2$ it crosses $N-1\to N$ and $s=b$. The lower rank lies in the interior piece. This count works also for $K=2$. In a second block $B'$ of $t$ different residues reflect the order, putting $B^-$ at the very bottom and $B^0$ in the interior. Its wraps are $1\to u$, and its compensating outer ranks are $1+s$ for the same range of $s$.

Choose $t$ so that none of the outer ranks in (4) or their reflections is tiny, and so that

$$
3t/2+1\notin S,\qquad k-3t/2\notin S.\tag{5}
$$

Consider thirteen scales $m_i=4^i\lceil(\log k)^2\rceil$, $0\le i\le12$, and even $t$ in $[m_i,1.1m_i]$. The possible distance intervals $[m_i/2,1.65m_i]$ at different scales are disjoint, and the largest distance is less than $(k-1)/2$ for large $k$. Each tiny coordinate therefore forbids at most one scale, including both ends. At most twelve are tiny, leaving one scale. In it the two requirements (5) rule out only $O(|S|)$ even $t$; there are $\Omega((\log k)^2)$ possible even $t$. We obtain $t=O((\log k)^2)$ uniformly in $K,N,d$.

### 6.3. Physical buffers and target neighborhoods

Set $W=\lfloor k^{3/4}\rfloor$. Retain targets $j,u$ at distance greater than $2W$ from the ends and greater than $4W$ from each other, with their radius-$W$ neighborhoods wholly contained in $G$. The excluded pairs number

$$
O\big(kW+k(2W+1)|[k]\setminus G|\big)=o(k^2),
$$

because $|[k]\setminus G|=O(k^{1/12}\log k)$. Also $KtL=O(k^{2/3}(\log k)^4)=o(W)$.

Use $2t+2$ individual active residue chains in physical order: first the $t$ of $H$, then the $t$ of $B'$, then two adjustment chains $M_1,M_2$. Assign to every active chain $L$ auxiliary residue chains immediately before and $L$ immediately after it, for a total of $c=2L(2t+2)$ auxiliaries. The remaining $d-2t-2-c$ residues form an initial interval; divide it into three groups $G_1,G_2,G_3$ of positive sizes $g_1,g_2,g_3$ below. These reservations are possible because $c=O((\log k)^4)=o(d)$.

An active chain has at most two rows containing unequal arrows: for $H,B'$ its wrap and its separated-boundary seam, and for an adjustment chain its wrap and its possible cut. Give each auxiliary one independent contiguous absolute piece, ordered with a wrap in a row different from these two rows of its adjacent active chain. There is an unused row since $N\ge3$. At every unequal active step the $L$ preceding physical positions and the $L$ following ones, namely its auxiliaries, are therefore diagonal. Auxiliary changes need not be isolated from one another.

### 6.4. The absolute arrangement

Give the three groups $G_i$ simultaneous wraps in row zero as in Section 6.1. Each adjustment chain uses that same order, but is cut into a lower and upper piece; inserting groups between the pieces creates at most one additional unequal arrow in that chain. Denote the two interior pieces $H^0,B^0$ by $X_1,X_2$ in increasing order of their targets (so if $j<u$, $X_1=H^0$). Put the pieces and all groups in this absolute order:

$$
B^-,\ G_1,\ M_1^-,\ X_1,\ M_1^+,\
\text{auxiliaries},\ G_2,\ M_2^-,\ X_2,\ M_2^+,\ G_3,\ H^+.\tag{6}
$$

The adjustment chains are physically after all $H$ and $B'$ residues. Throughout their row-zero wraps, each adjustment chain therefore contributes the same $K$ vertices to each target window. Choose the cut of $M_1$ so that exactly $z_1$ of those $K$ vertices lie in $M_1^-$; choose the cut of $M_2$ so that exactly $z_2$ lie in $M_2^+$, with $0\le z_1,z_2<K$. These cuts exist by a first-hit count from the corresponding lower or upper end.

The target equations can be read directly from (6). In row zero before the $H$ wraps, the window of each active block contains the levels $N$ and $N-1$ (their physical rows are $0$ and $N-K$, both in rows $0,\ldots,K-1$). The outer piece of $B'$ contributes $3t/2$ vertices during all $H$ wraps; during all $B'$ wraps, the outer piece of $H$ contributes only $t/2$, since all its $t$ level-$N$ vertices have been replaced. If $j<u$, these facts give

$$
j=1+3t/2+Kg_1+z_1,\qquad
u=k-t/2-Kg_3-z_2.\tag{7}
$$

If $j>u$, the whole $B'$ block lies at or below the entering maximum of its inner piece, and the whole $H$ block at or above the entering minimum of its inner piece. The equations become

$$
u=Kt+Kg_1+z_1,\qquad
j=k-Kt+1-Kg_3-z_2.\tag{8}
$$

The two nonnegative Euclidean quotients and remainders determine $g_1,g_3,z_1,z_2$ in each case. Take $g_2=d-2t-2-c-g_1-g_3$. The target gap and end margins imply all three quotients are positive for sufficiently large $k$: the adjustments and reservations cost at most $O(K(t+c))=o(W)$ ranks. The same equations hold for every individual wrap of each active block because of the reversed residue order within every level; each newly entering vertex in $H^0$ has local minimum rank, and each entering vertex in $B^0$ has local maximum rank.

### 6.5. Check every possible non-diagonal transition

The main active arrows are precisely the $t$ copies of $k\to j$ and the $t$ copies of $1\to u$, isolated physically by the auxiliaries. Their compensating outer ranks are not tiny, by construction of $t$; their inner ranks lie within $O(Kt)$ of their respective targets, so belong to $G$. All ranks used by adjustment chains lie within $O(Kt)$ of the respective target. The auxiliaries, placed just after $M_1^+$, lie within $O(K(t+c))$ of the lower target, and hence in $G$. These are the only active or auxiliary changes, since an internal chain transition within one contiguous absolute piece is diagonal.

For the three contiguous giant groups only their row-zero wraps can be unequal. The only endpoints of such wraps outside the two target neighborhoods can be the bottom endpoint of $G_1$ and top endpoint of $G_3$. At every giant wrap, all active residues are physically later, so their two extreme pieces still contribute $3t/2$ vertices each. Those two exceptional ranks are exactly $3t/2+1$ and $k-3t/2$ and avoid $S$ by (5). The other giant endpoints differ from one target by $O(K(t+c))=o(W)$. Thus all giant and auxiliary changes have both endpoints outside $S$. The isolated active changes have the compatibility properties in Section 4. Applying the propagation there gives a coloring whenever (3) holds.

All decisions in this construction are fixed by $(j,u,t)$, with the cuts and auxiliary wrap rows chosen deterministically from the geometric data. We can enumerate all such parameter choices before knowing the core. Together with the small-divisor family this makes the extraction in Section 2 legitimate, and its number of tests is polynomial in $k$, uniformly across $d,K,N$.

## 7. From almost-all pairs to dense final fibers

Define $J_k=\{j:C_k\cap C_j\ne\varnothing\}$ and $J_1=\{u:C_1\cap C_u\ne\varnothing\}$. By the two constructions, every pair in $J_k\times J_1$ must belong to the exceptional set, so $|J_k||J_1|=o(k^2)$. Reflect the ranks if necessary to arrange $|J_k|=o(k)$. This reflection is legitimate because reversing the vertex order reverses all ranks, preserving colorability and all the reflected tests. We do not require disjoint first and last projections yet.

Let $A=C_k$, $B=C\setminus A$, $a=w(A)$, $b=1-a$. There are $m=k-|J_k|=k-o(k)$ nonfinal projections contained in $B$. Therefore

$$
\frac1{ek}-\varepsilon<q\le a b^m.\tag{9}
$$

The quantity $ka$ tends to one uniformly in the parameters. Indeed, it is bounded away from zero since $q\le a$, and bounded above since $b^m\le e^{-am}$ and $m/k\to1$. Any limit point $t$ of $ka$ satisfies $te^{-t}\ge1/e$ by (9) and $k\varepsilon\to0$, so $t=1$, the unique maximizer. The same inequalities imply $kp\to1/e$.

For $c\in A$ write $\mathcal K(c)=\{t\in\mathcal K:t_k=c\}$. In the $m$ separated coordinates, the core fiber at $c$ is empty. In each of the other $k-1-m$ nonfinal coordinates its conditional mass is at most $a$, since its last coordinate lies in $A$. Euler's equation (1) and the uniform conditional loss (2) give

$$
\mu_{k=c}(\mathcal K)
  \ge kp-k\varepsilon-(k-1-m)a=e^{-1}-o(1).\tag{10}
$$

For any set $I$ of one or two distinct nonfinal ranks, the ambient mass of $\mathcal K(c)$ conditioned on the last coordinate is at most the projection mass on $I$ multiplied by $b^{m-|I|}$, using the remaining separated coordinates. Thus

$$
w^{\otimes I}\big(\pi_I\mathcal K(c)\big)
 \ge \frac{e^{-1}-o(1)}{b^{m-|I|}}=1-o(1).
$$

For all sufficiently large $k$, every such projection has mass greater than $.99$, uniformly in $c$ and $I$. At this point much simpler vertex orders suffice: every nonfinal one- or two-coordinate requirement can be propagated within any chosen final-color fiber by the argument of Section 4.

## 8. Exact separation and exact deficit compensation

First prove every tuple $t\in T$ with final color in $A$ belongs to $T^*=B^{k-1}\times A$. Suppose instead $t_k=y\in A$ and $t_j=z\in A$ for $j<k$. Choose a vertex order where $v_0$ is the global maximum, $v_r$ the second maximum, and $v_i,v_{k+i}$ are consecutive in the absolute order for $1\le i<r$. The rank of $v_k$ in $e_1$ can be chosen to be $j$: each pair contributes one vertex to this window, the remaining vertices are singletons, and $v_r$ is already its maximum, so arrange $v_k$ and the other blocks or singletons accordingly.

The transitions at $0,1,\ldots,r$ are $k\to j$, then diagonals for $1\le i<r$, then $k\to k$ at $r$. Each pair of windows in all remaining transitions has the common maximum $v_0$, so the arrow uses only nonfinal ranks. Use $t$ in $e_1,\ldots,e_r$, a tuple in $\mathcal K(z)$ in $e_0$, and one in $\mathcal K(y)$ in $e_{r+1}$. These agree at the first designated transitions. On the remaining path from $e_{r+1}$ to $e_0$ choose any fixed final-color fibers for the interior edges. All constraints are nonfinal, and the incoming and outgoing vertices of each interior edge are distinct. The projection bounds above and the same propagation as in Section 4 choose the requisite tuples, giving a contradiction. This proves

$$
\{t\in T:t_k\in A\}\subseteq T^*.\tag{11}
$$

In particular the core lies in $T^*$. Put $P=ab^{k-2}$, so $P\sim1/(ek)$, and define the deficient first colors

$$
D=\{x\in B:\mu_{1=x}(\mathcal K)<.95P\},\qquad d_0=w(D).
$$

For $x\in B\setminus D$ every singleton projection of the first-color fiber in coordinates $2,\ldots,k-1$ has mass at least $.95b>.9$: the conditioned full product mass is $P$, and restricting one of its nonfirst, nonfinal coordinates to a projection of mass $s$ bounds the fiber by $s a b^{k-3}$. Now we claim every exterior tuple must have first or last color in $D$:

$$
t\in T,\quad t_k\in B
\quad\Longrightarrow\quad t_k\in D\text{ or }t_1\in D.\tag{12}
$$

For a contradiction let $x=t_k\in B\setminus D$.

**Case 1: $t_1=y\in B\setminus D$.** Take the three smallest vertices in increasing order as $v_0,v_1,v_{k+1}$, and the largest two in increasing order as $v_{k-r},v_k$. They are distinct since $2\le r\le k-2$. The arrows at $0,1,k$ are respectively $1\to k,1\to1,k\to k$. Every other arrow uses nonfinal ranks, since $v_k$ is the common maximum for the windows from $e_1$ through $e_k$, and $v_{k-r}$ for the wrapped remainder. Assign $t$ to $e_1$, a core tuple of first color $x$ to $e_0$, and one of first color $y$ to $e_2$. The first two arrows are satisfied automatically. Fix the same final color $c\in A$ in the two core tuples adjacent to the arrow at $k$. On the paths between these prescribed edges use arbitrary fixed final-color fibers for interior edges. The remaining endpoint requirements for the first-color fibers are neither first nor last ranks: the remaining changed vertex is distinct from the vertex used at the corresponding first-rank arrow, and is not the common maximum. Thus their singleton projections have mass greater than $.9$, and the interior pair projections have mass greater than $.99$. Propagation closes both paths.

**Case 2: $t_1=z\in A$.** Take the two smallest vertices in order as $v_0,v_1$, and the three largest in order as $v_{k+1-r},v_k,v_{k+1}$. Again these are distinct. The arrows at $0,1,k+1$ are $1\to k,1\to k,k\to k$. The remaining arrows use nonfinal ranks: the common maximum after $e_1$ is $v_{k+1}$ through $e_{k+1}$, and then $v_{k+1-r}$. Use $t$ in $e_1$, a core tuple with first color $x$ in $e_0$, and a tuple in $\mathcal K(z)$ in $e_2$. If $r>2$, fix a shared last color at the arrow $k+1$ and propagate as above. If $r=2$, this arrow is the closing arrow into $e_0$. Choose a first-color-$x$ core tuple in $e_0$ first; fix its own last color for the other side of the closing arrow. The remaining path consists of nonfinal constraints from $e_2$ through $e_{k+1}$, and propagates through the dense final fibers. This separately handles the smallest noncoprime residue.

In both cases the chosen tuples give a coloring, a contradiction. This establishes (12).

All exterior tuples are outside the core and, by (12), have first or last color in $D$. The conditioned bound (2) therefore gives

$$
\mu(T\setminus T^*)\le2d_0\varepsilon.
$$

On the other hand, for each first color $x\in D$, the conditioned mass of missing tuples in $T^*$ is at least $.05P-\varepsilon$. Thus

$$
\mu(T^*\setminus T)\ge d_0(.05P-\varepsilon).
$$

For sufficiently large $k$, $.05P\ge3\varepsilon$ so missing mass pays for all exterior mass, even if $d_0=0$. Consequently

$$
p\le \mu(T^*)=a(1-a)^{k-1}\le\delta_k,
$$

contradicting the assumed mass above $\delta_k$. This finishes the noncoprime proof.

## 9. Effective constants and formal correspondence

Sections 4–8 present the geometric argument in asymptotic notation to separate its mechanisms from the numerical bounds. The formal proof does not take a limit or assume an unspecified threshold. It makes the following choices on an integer slab, using a distinct symbol $s_0$ for the slab index (to avoid confusion with a color mass):

$$
512\le s_0,\quad 2^{120s_0}\le k<2^{120(s_0+1)},\quad
R_0=2^{2s_0},\quad h=R_0+2,\quad L=2h,
$$

$$
M=2^{40s_0},\qquad W=2^{90s_0},\qquad \rho=2^{-10s_0}.
$$

Every $k\ge2^{61440}$ is in such a slab. The formal small-divisor branch is $d<M$, not $d<k^{1/3}$; its complementary branch is $d\ge M$. The dyadic thresholds guarantee the same inequalities with uniform explicit room. The thirteen large-divisor scales are $4^iR_0$ rather than $4^i\lceil(\log k)^2\rceil$. For the set $S$, the cutoff $2^{s_0-2}$ on matching size or bad singleton count suffices since $.9^8<1/2$ and $q>1/(3k)$. The resulting exact bounds are

$$
|S|\le2^{s_0},\qquad |[k]\setminus G|\le2^{12s_0},\qquad
|\{\text{tiny ranks}\}|\le12.
$$

For the second bound, $(1-1/(2Q))^{2Q}\le1/2$ for $Q=2^{10s_0}$, so the count of such ranks is below $2Q(120(s_0+1)+2)$ before adding $S$. For the third, thirteen such restrictions have mass at most $2^{-130s_0}<1/(3k)$. The lower end scale has order $2^{2s_0}$, vastly more than $2|S|$, so the even-size choice survives (5).

The small-divisor chain size is at least $k/M\ge2^{80s_0}$, while the separation cost $dL$ is less than $2^{42s_0+2}$. In the large-divisor case the reserved block sizes satisfy $t<2^{2s_0+25}$ and $c<2^{4s_0+32}$, so $K(t+c)<2^{84s_0+153}\ll W$. The total forbidden neighborhoods can be covered using $W\,2^{12s_0}=2^{102s_0}\ll k$. The formal proof makes all absolute-error estimates and exceptional-pair counts explicit rather than using these asymptotic comparison symbols.

For clarity, the exact finite certificate in the Lean code gives the following stronger data: a palette-independent family of at most $2^{10}k^{10}$ actual rank words, each from an actual vertex order, such that for any rank sets satisfying the three bounds above, a bad-pair set $\mathcal B$ with

$$
10^{26}|\mathcal B|\le k^2
$$

covers all pairs not realized by a good word. A good word has at least one isolated $k\to j$ arrow and every unequal arrow is either between two ranks outside $S$, or isolated and of form $k\to j$, $1\to u$, or joining a rank in $G$ to a nontiny one (in either direction). This is sufficient for Section 4's coloring implication; no extra unsupported claim on rank words is needed.

At most $2^{15}k^{12}$ distinct-coordinate tests are used. The exact loss is
$\varepsilon=2^{15}k^{12}3^{-R_0}$, with $k\varepsilon<10^{-12}$. The pair count gives $\min(|J_k|,|J_1|)\le10^{-13}k$, so after orienting appropriately at least $(1-10^{-12})k$ coordinates are separated. Equation (9) then forces $199/200<ka<201/200$ using the elementary maximum of $t e^{-t}$ (the proof quantifies the strict decrease away from its maximum). The conditioned Euler bound (10) is greater than $e^{-1}-3\cdot10^{-12}$, and all nonfinal one- and two-coordinate projection masses are greater than $.99$. These margins suffice for the exact separation and deficit argument, including $\varepsilon\le .05P/3$. The code proves these bounds with rational constants and real inequalities throughout.

The source modules provide the following correspondence:

| Step | Formal definitions and proofs |
| --- | --- |
| Weighted palettes and actual rank words | The TC and GC modules define mass, weights, actual ordered windows, their overlaps, and consistent tuple colorings. PaletteBound quantifies over every finite nonempty color type, every finite tuple set and every normalized nonnegative real weight, and assumes nonadmission of the ordered cycle coloring. |
| Coprime lengths | The CC modules construct the rank-word certificates, conditioned core, and exact weighted upper bound. The fs_coprime_minimal_palette_bound declaration uses that construction at the threshold 1321. |
| Noncoprime core and numerical bounds | FSTapeData, FSSlab, FSArithmetic, FSScaleChoice, FSLongKernel, FSProductMatching, and FSOverlapCount. |
| Both actual order families | The FSSmall and FSLarge modules build the two finite families, prove physical separation, count exceptional coordinates and pairs, and certify that their words come from actual orders. The two builders are defined concretely in the final result module. |
| Propagation, Euler and exact payment | FSLinearClosure, FSPairPath, FSTapeClosure, FSMainCore, FSEuler, the FSFinal modules, FSDeficit, and FSFullDensity. |
| All lengths and the headline results | FSTransfer and FSResult. |

In particular the final palette theorem `LSZTightCycles.GeneralCycle.fs_all_minimal_palette_bound` requires only the stated integer hypotheses $k\ge2^{61440}$, $2\le r$, and $r<k$ or $r=k+1$. Neither family existence, a rank certificate, nor a new mathematical estimate is an external premise of that theorem.

The density theorem `LSZTightCycles.GeneralCycle.fs_full_uniform_turan_density` uses a real-valued density function abstractly, with three explicit published implications: a palette bound implies a corresponding density upper bound (LSZ Theorem 2.2 and Lemma 2.6); the density is at least $\delta_k$ at every admissible length (Lemma 3.1); and equality transfers by the homomorphism closure (Corollary 2.5). These are not new assertions and are not themselves re-proved in Lean. Instantiating them with the uniform density of the source article and applying the checked transfer yields the equality for every $\ell\ge k+2$ with $k\nmid\ell$.

This proves the eventual-uniformity range of Problem 7.1. It is not a proof for every $k\ge5$. No optimized threshold or assertion of absolute priority is made.

## 10. Consequences at much smaller uniformities

Section 3 and the transfer give useful conclusions already for $k\ge1321$. They use the same three published density and transfer implications, and do not require the noncoprime construction.

* If $\ell\ge k+2$ and $\gcd(k,\ell)=1$, the appropriate minimal length is coprime to $k$, so adding the requisite nonnegative multiple of $k$ proves the equality. In particular every prime $k\ge1321$ satisfies Problem 7.1 at every admissible length, since its nonzero residues are all coprime.
* For every $k\ge1321$, including composite $k$, equality holds whenever $\ell\ge k^2$ and $k\nmid\ell$. To see this, write $r=\ell\bmod k$ with $1\le r<k$. The coprime minimal lengths $2k+1$ and $2k-1$ have residues $1$ and $-1$. If $2r<k$, take $r(2k+1)$; otherwise take $(k-r)(2k-1)$. In each case the length is strictly smaller than $k^2$, is a positive multiple of a solved coprime length, and has residue $r$ modulo $k$. The source's Corollary 2.5 gives equality at that length and then at $\ell$ by adding a nonnegative multiple of $k$ (using the published lower bound). Thus the quadratic length cutoff follows without the enormous uniformity threshold needed for all lengths.

These are explicit corollaries of the new coprime upper bound and the known transfer, not independent proof mechanisms. They correspond in the corollary module to the declarations `LSZTightCycles.GeneralCycle.fs_coprime_uniform_turan_density`, `LSZTightCycles.GeneralCycle.fs_prime_uniform_turan_density`, and `LSZTightCycles.GeneralCycle.fs_quadratic_uniform_turan_density`, respectively.
