# Nonexistence of nontrivial balanced β-designs: proof

This is an unsigned proof note. It describes the argument of the Lean formalization, including the strengthened finite cutoff for the quadratic case and the uniform two-logarithm bound. The two published analytic inputs of Laurent and Axler are explicit hypotheses in Lean; the even-radius odd-graph corollary also uses the public preprint Johnson perfect-code theorem of Etzion, Zhang and Zhong. All new inferential steps are checked with the repository pin; see the verification record for the exact external premises and build coverage.

## 1. Statement and scope

Let $U$ be a set of size $2k$, and let $\mathcal C$ be a family of distinct $k$-subsets of $U$. Write
$$
 d_J(B,D)=k-|B\cap D|
$$
for Johnson distance. Call the family balanced β$(R)$ if distinct blocks have $d_J(B,D)\ge2R$, and every $(k-1)$-subset $X$ of $U$ has exactly one block $B$ with $|X\cap B|\ge k-R$. Call it nontrivial if two distinct blocks have positive intersection.

**Theorem.** No nontrivial balanced β$(R)$ family exists for any integer $R\ge2$.

In the notation of Bannai and Noda [1], the original problem has maximum intersection $d$, $k=d+2R$ and $v=2d+4R=2k$. We resolve the nontrivial interpretation $d>0$; the literal wording of Problem 3 omits this exclusion, but Remark (1) gives the trivial complementary-pair examples. Their coverage condition is on $(d+2R-1)$-sets, with intersection threshold $d+R$. Our statement allows the maximum intersection to be merely at most $d$. Coverage is automatically unique, since two covering blocks would intersect in at least $2(k-R)-(k-1)=k-2R+1$ points. If $k>2R$, the construction in Section 2 produces two blocks intersecting in exactly $k-2R>0$ points. Thus the theorem proves the nontrivial interpretation of [1, §6, Problem 3]. The complementary-pair examples with $d=0$ are not excluded.

The cases $R\equiv2\pmod4$, in particular $R=2$, were already excluded by Noda [2], as recorded in [1, §6]. We give an elementary proof for $R=2$, then treat all $R\ge3$ by a common structural reduction followed by arithmetic. The localization and prime-power method is adapted from [3, Lemma 4.4 and §6]; the present proof concerns β-designs, not ordinary Johnson perfect codes. Section 9 explains the connection with Godsil's problem on perfect codes in odd graphs. The original source and prior work were reviewed, but absence of an earlier full proof in the searches is not a guarantee of absolute priority.

## 2. Two Steiner systems and the parameter restriction

Assume a balanced β$(R)$ family exists with $k>2R$. Fix a block $B$, an $(R+1)$-set $T\subseteq B$, and an $R$-set $S\subseteq U\setminus B$. The set $X=(B\setminus T)\cup S$ has size $k-1$. Its covering block $D$ is not $B$, since $|X\cap B|=k-R-1$. The bounds
$$
 k-R\le |X\cap D|\le |B\cap D|+|S\cap D|\le(k-2R)+R
$$
force equality throughout. In particular $|B\cap D|=k-2R$, $T\subseteq B\setminus D$, and $S\subseteq D\setminus B$. Both difference sets have size $2R$.

Fixing $T$ and varying $S$ gives a Steiner system $S(R,2R,k)$ on $U\setminus B$, with blocks $D\setminus B$. Fixing $S$ and varying $T$ gives $S(R+1,2R,k)$ on $B$, with blocks $B\setminus D$. Uniqueness follows from uniqueness of the covering block of $X$. A Steiner system $S(t,w,v)$ satisfies
$$
 \binom{w-t+j}{j}\mid\binom{v-t+j}{j}\qquad(0\le j\le t),
$$
by counting blocks through a fixed $(t-j)$-set. Thus
$$
 \binom{R+j}{j}\mid\binom{k-R+j}{j}\ (0\le j\le R),\qquad
 \binom{R-1+j}{j}\mid\binom{k-R-1+j}{j}\ (0\le j\le R+1). \tag{1}
$$
Taking $j=1$ gives $R\mid k$ and $R+1\mid k+2$. Hence $k=R((R+1)m+2)$ for $m\ge0$.

Fix $R-2$ points $T$ of a block of the first Steiner system. In its derived $S(2,R+2,k-R+2)$ system, choose a point $y$ outside the derived block. Each point $x$ of that block determines a distinct block containing $x$ and $y$, since a different block cannot meet the first one in two points. Thus at least $R+2$ blocks contain $y$. They partition all remaining points into sets of $R+1$ points, so $k-R+1\ge(R+2)(R+1)$. This excludes $m=0,1$. We have proved
$$
 k=R((R+1)m+2),\qquad m\ge2,\qquad k\ge2R(R+2). \tag{2}
$$
This is the argument of `Steiner.lean`.

### The known case $R=2$

Write $b=|\mathcal C|$. Each block covers $\Psi=k+k\binom{k}{2}$ of the $(k-1)$-sets, so $b\Psi=\binom{2k}{k-1}$. Suppose every $(k-3)$-set were contained in a block. It would be contained in exactly one, by the intersection bound. Then $b\binom{k}{3}=\binom{2k}{k-3}$. Eliminating $b$ yields
$$
 \Psi(k-1)(k-2)=\binom{k}{3}(k+3)(k+2).
$$
Substitution gives $k^2(k-1)(k-2)(k-4)=0$, impossible for $k>4$.

Thus there is an uncontained $(k-3)$-set $X$. For each 2-set $Y\subseteq U\setminus X$, let $D$ cover $X\cup Y$. Since $|X\cap D|\le k-4$, the inequality $|(X\cup Y)\cap D|\ge k-2$ forces $|X\cap D|=k-4$ and $Y\subseteq D\setminus X$. The 4-sets $D\setminus X$, for all such $D$, form $S(2,4,k+3)$, by uniqueness of the covering block. But (1) from the embedded $S(2,4,k)$ gives $6\mid\binom{k}{2}$, hence $4\mid k(k-1)$; (2) makes $k$ even, so $4\mid k$. The new system requires $6\mid\binom{k+3}{2}$, hence $4\mid(k+3)(k+2)$, a contradiction modulo 4. This proof of the known case is `R2Elementary.lean`; no external analytic or spectral premise is needed.

For the remaining proof take $R\ge3$ and put $r=R-1$.

## 3. Spectral factorization and root bound

Let $\mathcal A$ be the adjacency operator of $J(2k,k)$, the graph on the $k$-sets with two adjacent when their Johnson distance is one. Its degree is $k^2$. The minimum distance of a vertex from $\mathcal C$ is at most $R$, by deleting a point and covering the resulting lower set.

For a vertex in layer $j<R$, its nearest block is unique because blocks are separated by distance at least $2R$. A neighbor closer to a different block than to that block would give two blocks at distance at most $2j+1<2R$. The swap count therefore gives layer transitions $j^2,2j(k-j),(k-j)^2$ to layers $j-1,j,j+1$, respectively. For a vertex in layer $R$, each of its $k$ one-point deletions is covered by one nearest block. Each nearest block accounts for exactly $R$ deletions, so there are $k/R$ nearest blocks. Each gives $R^2$ neighbors in layer $R-1$, disjointly by separation. The last row has entries $kR,k^2-kR$ on layers $R-1,R$. All layers are nonempty: a $k$-set at distance $j\le R$ from any fixed block cannot be in a closer layer without violating separation.

The full distance partition is equitable and its quotient matrix $Q$, on indices $0,\ldots,R$, is tridiagonal with these rows. Radial functions embed injectively into the space of functions on $k$-sets, and the action of $\mathcal A$ on them is precisely $Q$.

For a $j$-set $T$ let $f_T(Y)=1_{T\subseteq Y}$. Direct counting of swaps gives
$$
 \mathcal A f_T=\theta_j f_T+(k-j+1)\sum_{a\in T} f_{T\setminus\{a\}},
 \qquad \theta_j=(k-j)^2-j. \tag{3}
$$
If $T\subseteq Y$, there are $k(k-j)$ admissible swaps; if exactly one point of $T$ is missing, there are $k-j+1$; otherwise there are none. The containment filtration spans the entire function space at level $k$, and (3) shows that the product of $x-\theta_j$ over $0\le j\le k$ annihilates $\mathcal A$, hence also $Q$. These eigenvalues are distinct. All subdiagonal entries of $Q$ are positive. The vectors $e_0,Qe_0,\ldots,Q^Re_0$ are independent, since the $j$-th vector vanishes at indices greater than $j$ and has a positive entry at $j$. The minimal polynomial has degree $R+1$ and equals the characteristic polynomial. Thus $Q$ has $R+1$ distinct integral eigenvalues chosen from (3).

Its principal eigenvalue is $k^2$, with constant eigenvector, and the vector $u_j=(-1)^j/\binom{k}{j}$ gives eigenvalue $-k$ by direct substitution in each row, including the last. The other $r$ eigenvalues have the form
$$
 \lambda_i=a_i(a_i+1)-k,\qquad 1\le a_i\le k-1\quad(1\le i\le r), \tag{4}
$$
with distinct integral $a_i$.

To bound these indices let $v$ be an eigenvector for $\lambda<k^2$. Choose its sign so that $v_R\le0$ and some coordinate exceeds $v_R$. This is possible: if $v_R<0$ and all coordinates are at most $v_R$, the last row gives $\lambda v_R\le k^2v_R$, a contradiction; if $v_R=0$, choose the sign of a nonzero coordinate. Put $w=v-v_R\mathbf1$ and $z_j=\binom{k}{j}w_j$. We have $z_R=0$, some $z_j>0$, and $Qw\ge\lambda w$ componentwise. Choose a positive maximum coordinate $z_j$, necessarily with $j<R$. After binomial scaling the off-diagonal entries in row $j$ are $j(k-j+1)$ and $(k-j)(j+1)$. The last coordinate contributes zero. Therefore
$$
 \lambda\le2j(k-j)+j(k-j+1)+1_{j+1<R}(k-j)(j+1).
$$
Adding $k$, the right side is at most $4rk$: for $j\le R-2$ the sum is $4jk-4j^2+2k$, and for $j=R-1$ it is at most $(3j+1)k$. When $R=3$ the row bounds give $7k$. Consequently, for $A=\max_i a_i$,
$$
 a_i(a_i+1)\le4rk,\qquad A(A+1)\le4rk,\qquad 2A+1\le k. \tag{5}
$$
For the last inequality, if $k\le2A$ then $k^2\le4A^2<4A(A+1)\le16rk$, contradicting $k\ge16r$ from (2) when $R\ge4$; for $R=3$, use the sharper $7k$ bound and $k\ge30>28$.

Define
$$
 F=\Phi(k,R)=\sum_{j=0}^r\binom{k-1}{j}\binom{k+1}{j+1}.
$$
The number of covered $(k-1)$-sets per block is $\Psi=\sum_{j=0}^r\binom{k}{j}\binom{k}{j+1}$, with $(k+1)\Psi=k\Phi$ term by term. Counting coverage gives $|\mathcal C|F=\binom{2k}{k}$.

Let $P(x)=(x+k)\prod_{i=1}^r(x-\lambda_i)$, the monic degree-$R$ nonprincipal polynomial. By Cayley–Hamilton, $P(Q)e_0$ belongs to the principal eigenspace. This eigenspace consists of constant vectors, by the row recurrence starting at index zero. Entry $(R,0)$ of $P(Q)$ is obtained only from $Q^R$, and only from the path through consecutive layers:
$$
 (P(Q))_{R0}=kR(r!)^2.
$$
Lifting to the graph shows $P(\mathcal A)1_{\mathcal C}=kR(r!)^2\mathbf1$. Summing over the graph gives $P(k^2)=kR(r!)^2F$. Evaluation of each factor of $P$ gives the key exact identity
$$
 \boxed{r!R!F=(k+1)\prod_{i=1}^r(k-a_i)(k+a_i+1).} \tag{6}
$$
Each paired factor equals $k(k+1)-a_i(a_i+1)\ge k(k+1-4r)$, hence
$$
 k^{r+1}(k+1-4r)^r\le r!R!F. \tag{7}
$$

These spectral and counting steps correspond to `Neighbours.lean`, `Invariant.lean`, `Profile.lean`, `Inclusion.lean`, `Intertwine.lean`, the quotient and projector modules, `ActualSpectral.lean`, `Moments.lean`, `Width.lean`, and `MassLower.lean`.

## 4. Strength and localization of prime powers

The centered indicator $g=1_{\mathcal C}-F^{-1}\mathbf1$ satisfies $P(\mathcal A)g=0$. Put $t=k-A-1$. For $0\le j\le t$, $P(\theta_j)\ne0$: by (4), the eigenvalue at level $j$ has root index $k-j>A$. The adjacency operator is self-adjoint. By induction on $|T|$, (3) gives
$$
 0=\langle P(\mathcal A)g,f_T\rangle
 =P(\theta_{|T|})\langle g,f_T\rangle,
$$
since all smaller-set moments vanish. Thus every moment through level $t$ vanishes, and counting blocks containing a fixed $j$-set gives
$$
 F\mid\binom{2k-j}{k-j}\quad(0\le j\le t). \tag{8}
$$
Set $\ell=A+1$ and $M=k+\ell$. Substituting $j=t-i$ in (8) and using binomial symmetry gives $F\mid\binom{M+i}{k}$ for $0\le i\le k-\ell$. Successive finite differences using Pascal's identity reduce the lower index by one each time. Hence
$$
 F\mid\binom{M}{j}\quad(\ell\le j\le k),\qquad M\ge3\ell-1. \tag{9}
$$

We recall and prove the localization argument of [3, Lemma 4.4]. Every positive integer $d\le k$ has a multiple in $[\ell,k]$: use $d$ itself if $d\ge\ell$, otherwise the first multiple at least $\ell$, which is at most $2\ell-2\le k$. For prime $p\mid F$, let $p^s$ be the largest power not exceeding $M$. If $p^s\le k$, choose a multiple $j$ of it in the band. Adding $j$ and $M-j$ in base $p$ has no carries, so Kummer's theorem contradicts (9). Thus $k<p^s\le M$, and $s>0$. Now choose a multiple of $p^{s-1}$ in the band, possible since $p^{s-1}\le M/2\le k$. There is no carry below position $s$, exactly one at that position (both summands are below $p^s$, but their sum is not), and none above. Thus some binomial coefficient in (9) is divisible by $p$ only to the first power. We obtain
$$
 F\text{ is squarefree},\qquad k<p^{s_p}\le M=k+A+1\quad(p\mid F). \tag{10}
$$
All exponents $s_p$ are positive integers. This proves rather than assumes the central-band result (`Moments.lean`, `Localization.lean`, `BinomialGCD.lean`).

## 5. The exceptional small radii

### $R=3$: finite Pell reduction by a product bound

For $R=3$, the characteristic polynomial of the explicit quotient matrix, after removing the principal and bottom factors and setting $y=\lambda+k$, has quadratic factor
$$
 y^2-(6k-10)y+6(k-1)(k-2).
$$
Write its roots as $z_a=a(a+1)<z_b=b(b+1)$, where $0<a<b<k$. Equation (2) gives $k\equiv6\pmod{12}$, and the quadratic relations are
$$
 z_a+z_b=6k-10,\qquad z_az_b=6(k-1)(k-2). \tag{11}
$$
They imply $z_b<5k$: if $z_b\ge5k$, then $z_a\le k-10$, $z_b<6k$, and the product is too small. Modulo 3, at least one of $a,b$, call it $c$, satisfies $c\equiv1\pmod3$. Also $2\mid F$: the two paired factors in (6) are $k(k+1)-z_a$ and $k(k+1)-z_b$, both even. Their sum is 2 modulo 4 by (11) and $k\equiv2\pmod4$, so one is divisible by 4 and their product by 8. The left side of (6) is $12F$.

Let $B=k-c$. For $k\ge144$, write $T=\lfloor\sqrt k\rfloor$, so $T\ge12$. The bound $z_b<5k$ implies $b+1\le3T$, and therefore
$$
 1<B<k,\quad B\ge k-3T,\quad M\le k+3T,\quad3\nmid B.
$$
Every prime factor of $B$ divides $F$: prime 2 was handled above, prime 3 is absent, and for primes at least 5 the factor $B\mid12F$ in (6) suffices. Thus (10) holds for every prime dividing $B$, and for prime 2. We do **not** assume $B$ squarefree.

Put $u=s_2$, $Q=\prod_{p\mid B}s_p$, $e_p=v_p(B)Q/s_p$, and $N=\sum e_p$. Then
$$
 B^Q=\prod_{p\mid B}(p^{s_p})^{e_p}>B^N,\qquad B^Q\le M^N.
$$
Since $N<Q$, we obtain $B^Q\le M^{Q-1}$, or $M\le(M/B)^Q$. Moreover $B\ge T^2-3T\ge3T^2/4$ and $M-B\le6T$, so
$$
 (M/B)^T\le(1+8/T)^T\le(1+1/T)^{8T}\le e^8<3^8<2^{13}.
$$
Using $2^u\le M$ gives $Tu<13Q$. Removing prime 2 from the product (or using $u\ge1$ if 2 does not divide $B$),
$$
 T<13\prod_{\substack{p\mid B\\p\ne2}}s_p. \tag{12}
$$

The odd-prime exponents in (12) are pairwise coprime. Otherwise two localized powers would be $x^d<y^d$ with $d\ge2$ and distinct odd integral bases, so $y\ge x+2$. As $x^d>k\ge T^2$, we have $x^{d-1}>T$, and the gap exceeds $4T$ by the binomial theorem, whereas the interval has width at most $3T$. Also $M<2k<2^{u+1}$, so all exponents are at most $u+1$. There are at most nine odd primes below 37 other than 3, namely $5,7,11,13,17,19,23,29,31$. For $p\ge37>2^5$, $s_p\le\lfloor(u+1)/5\rfloor$.

Write $L_n=\mathrm{lcm}(1,\ldots,n)$, with $L_0=1$. The elementary estimate $L_n\le4^n$ follows by letting $m=\lceil n/2\rceil$. A prime-power jump beyond $m$ and at most $n$ contributes a factor of its prime to $\binom n{\lfloor n/2\rfloor}$ by Kummer's theorem, and at most one jump per prime is possible. Hence $L_n\mid L_m\binom n{\lfloor n/2\rfloor}$ for $n\ge2$. Induction uses $\binom n{\lfloor n/2\rfloor}\le2^n$ for even $n$ and $\le2^{n-1}$ for odd $n$ (the two equal central terms). Since pairwise coprime integers bounded by $n$ have product dividing $L_n$, (12) gives
$$
 T<13(u+1)^9 4^{\lfloor(u+1)/5\rfloor}.
$$
But $2^u\le M<2k$ implies $T\ge2^{\lfloor u/2\rfloor-1}$ for $u\ge1000$. The reverse strict inequality
$$
 13(u+1)^9 4^{\lfloor(u+1)/5\rfloor}<2^{\lfloor u/2\rfloor-1}\qquad(u\ge1000)
$$
is an exact integer certificate: check the ten bases $1000\le u\le1009$, then advance by ten. The right side multiplies by 32 and the left by at most 32, because $(u+11)^9\le2(u+1)^9$, which follows from $100(u+11)\le101(u+1)$ and $101^9<2\cdot100^9$. Therefore $u<1000$ and $k<2^{1000}$. The same cutoff includes $k<144$.

Finally set $h=k-2$, $x=(z_b-z_a)/2$. Equation (11) gives
$$
 x^2-3h^2=1,\qquad z_a=3h+1-x,\qquad z_b=3h+1+x.
$$
Both $4(3h+1-x)+1$ and $4(3h+1+x)+1$ must be squares. All nonnegative Pell solutions arise from $(1,0)$ by the recurrence $(x,h)\mapsto(2x+3h,x+2h)$; its inverse $(2x-3h,2h-x)$ gives descent for $h>0$. The 528th iterate already has $h+2\ge2^{1000}$. The exact certificate checks every index below 528 with $h+2>6$ and even $h+2$: one radicand is strictly between consecutive integer squares. It uses the lower radicand except at index 4, $k=58$, where the lower radicand is a square but the upper is not. The independent verifier finds simultaneous squares only at $k=2,6$ among the even values of k in the enumerated range. This proves the contradiction. The proof, including the product cutoff (not the earlier weaker logarithmic cutoff) and all finite certificates, is in `SmallCharpoly.lean`, `ThreeRoots.lean`, `ThreeCutoff.lean`, `LcmBound.lean`, `Pell.lean`, and `ThreeFour.lean`.

### $R=4$: an integer discriminant gap

The residual monic polynomial for $R=4$ is
$$
 y^3+(28-12k)y^2+(36k^2-156k+156)y-24(k-3)(k-2)(k-1).
$$
Its three roots would be distinct triangular indices $a_i(a_i+1)$, so its discriminant must be an integral square, the square of the product of the pairwise root differences. Direct expansion gives
$$
 D=192(27k^6-432k^5+2898k^4-10408k^3+21087k^2-22892k+10476).
$$
Put $T=72k^3-576k^2+1560k-1397$. For $z=k-128\ge0$, polynomial identities give
$$
\begin{aligned}
 D-(T-1)^2&=96z^3+41472z^2+5864736z+272592540,\\
 T^2-D&=48z^3+12672z^2+921360z+10919545.
\end{aligned}
$$
As $T-1\ge0$, both are positive, excluding square $D$. The remaining admissible $k<128$ from (2) are $48,68,88,108$; their integer square-root floors are respectively $6709003,20080363,44741323,84147883$, with each discriminant strictly between consecutive squares. This completes the case (`SmallCharpoly.lean`, `R4Discriminant.lean`, `ThreeFour.lean`).

## 6. A uniform mass estimate for the remaining radii

The rest uses the reciprocal-exponent mass $S=\sum_{p\mid F}1/s_p$. By squarefreeness and localization,
$$
 \log F=\sum_{p\mid F}\log p\le S\log M. \tag{13}
$$
We give complementary upper estimates for $S$.

**Unit exponents.** If $s_p=1$, then $p>k$. By (6), $p$ divides one of its right-hand factors. It cannot divide a positive factor $k-a_i\le k$. Every other factor, including $k+1$, is less than $2k$ by (5); if divisible by $p$, it equals $p$. There are at most $R$ such factors, hence at most $R$ unit exponents.

**Square exponents.** If $k\ge4$, prime 2 cannot have exponent 2. Distinct odd primes are separated by at least 2. If there are more than $n_2$ localized prime squares, their least and greatest bases $l,u$ satisfy $u-l\ge2n_2$, and
$$
 u^2-l^2\ge4n_2l>4n_2\sqrt k.
$$
The interval of possible integral powers has width $M-k-1=A$. Consequently, if $A^2\le16n_2^2 k$ with $n_2>0$, there are at most $n_2$ square exponents.

**Higher exponents.** If the exponents attached to two distinct primes share a divisor $d\ge3$, their localized powers are distinct integral $d$-th powers $x^d<y^d$. The gap is at least $3x^{d-1}$, whose cube is greater than $27k^2$ since $x^d>k$. Therefore, provided $A^3\le27k^2$, the gcd of any two exponents attached to distinct primes is at most 2. Among exponents at least 3, at most one has no odd prime divisor (such an exponent is a multiple of 4), contributing at most $1/4$. From each other exponent choose an odd prime dividing it. The chosen primes are distinct by the gcd restriction, and each reciprocal exponent is at most the reciprocal of its chosen prime. Thus, if all exponents are at most $N$,
$$
 S\le R+\frac{n_2}{2}+\frac14+\sum_{3\le q\le N,\ q\text{ prime}}\frac1q. \tag{14}
$$
If one comparison prime is excepted from the exponent cap, its reciprocal exponent may be bounded separately and added to (14). These grouping and spacing arguments are in `Mass.lean`, `Spacing.lean`, and `SmallArithmetic.lean`.

### Forcing a comparison prime

Let $p$ be prime and $P=p^t$, and suppose $g=P-(R\bmod P)$ satisfies $1\le g\le P/4$, $g\le R$. Then (1) at $j=g$ implies $p\mid F$, as follows.

Since $P\mid R+g$, the valuation of $\binom{R+g}{g}$ is at least $t-v_p(g)$. Write $x=(k-R)\bmod P$. If $x+g<P$, Kummer's carry formula makes the valuation of $\binom{k-R+g}{g}$ equal to that of $\binom{x+g}{g}$, with no carries at or above the $P$-place. Nor are there carries in the first $v_p(g)$ places. This is too small for the required divisibility. Thus $P-g\le x<P$, and
$$
 P-2g\le b:=k\bmod P\le P-g-1. \tag{15}
$$
In particular $0<b$, $b+1<P$, and $2b\ge P$. Write $k=P\alpha+b$, and decompose $j=Pm+i$, $0\le i<P$. Lucas's congruence gives
$$
 \binom{k-1}{j}\binom{k+1}{j+1}
 \equiv\binom\alpha m^2\binom{b-1}{i}\binom{b+1}{i+1}\pmod p.
$$
For $i\ge b$ the first residual factor is zero, including the boundary $i=P-1$. The full residual sum equals $\binom{2b}{b}$ by Vandermonde's identity, which is divisible by $p$ because there is a carry at the $P$-place. Every complete block of $P$ indices contributes zero modulo $p$; so does the last partial block because its length is $R\bmod P=P-g>b$. Therefore $p\mid F$. This adapts the carry and Lucas arguments of [3, Lemmas 4.1–4.3] to the shifted sphere. All valuation and Lucas steps, including the boundary terms, are in `PrimeForce.lean`.

In particular every prime $R<p\le4R/3$ is forced, by taking $P=p$, $g=p-R$.

### A common consequence of Laurent's two-logarithm bound

For distinct primes $p,q$ and positive integral exponents $s,t$, let
$$
 \ell(p)=\max(1,\log p),\quad L=\ell(p)\ell(q),\quad
 B=t/\ell(p)+s/\ell(q),\quad H=\max(10,\log B+0.38).
$$
The precise published analytic input from Laurent [4, Corollary 2 and Table 1, row $m=10$], in the prime specialization of [3, Proposition 6.2], is
$$
 \log|s\log p-t\log q|\ge-25.2H^2L. \tag{16}
$$
The linear form is nonzero by unique prime factorization. Assume both powers lie in $(k,M]$, $k\ge1$, $M\le2k$, and that $(M-k)^2\le C_0k$ with $C_0>0$ and $\log C_0+1\le7L$. Writing $h=\log k$, the absolute linear form is strictly below $(M-k)/k$, since $\log(M/k)\le(M-k)/k$. Squaring and using (16) gives
$$
 h<\log C_0+50.4H^2L.
$$
Both $s\log p$ and $t\log q$ are at most $h+1$. The modified height differs from the logarithm only for prime 2, and $\ell(p)\le(3/2)\log p$. Hence $BL=t\ell(q)+s\ell(p)\le(5/2)(h+1)$. It follows that
$$
 B<17.5+126H^2<128H^2.
$$
For $H\ge10$, however, $128H^2<e^{H-0.38}$: at $H=10$, use $e>2.718$ and $e^{0.62}\ge1.62$, then multiply by $(H/10)^2\le e^{H-10}$. These rational comparisons are checked in Lean. If $H>10$, its definition would make $B=e^{H-0.38}$, a contradiction. Thus $H=10$, yielding
$$
 s\log p<\log C_0+1+5040\ell(p)\ell(q). \tag{17}
$$
This is the uniform argument in `LaurentCap.lean`. Only (16) is an external hypothesis; all numerical estimates following it are proved in Lean. Logs are natural throughout.

## 7. Radii $5\le R\le23$

### Finite range

For $k<10000$, (2) leaves exactly 1,550 parameter pairs. For each pair let
$$
 A_0=\left\lfloor\frac{\sqrt{16(R-1)k+1}-1}{2}\right\rfloor,\qquad M_0=k+A_0+1.
$$
The finite certificate supplies its integer $A_0$ and checks $4(R-1)k<(A_0+1)(A_0+2)$, so the actual $A$ is at most $A_0$. For 658 rows it exhibits a prime whose square divides $F$. For 882 rows it exhibits a prime $p\mid F$ and consecutive powers $p^e\le k<M_0<p^{e+1}$, so no power of $p$ lies in $(k,M_0]$. These contradict (10). The remaining ten rows, all at $R=5$, exhibit an integer divisor $q>1$ of $F$ coprime to every product of 100 consecutive integers in blocks covering $[1,M_0]$. Any prime divisor of $q$ would have to be at most $M_0$ by localization and would divide one of these products, a contradiction. No primality of the possibly large divisor $q$ is assumed.

The 33 small prime witnesses are proved prime by `norm_num`; the 1,550 rows in 121 blocks use ordinary kernel `decide` in `FiniteCases.lean`. The separate script `../scripts/verify_finite_literal.py` re-parses the literal witness rows and checks them by independent integer arithmetic; it also rejects four deliberately corrupted witnesses. The product of all primes with a power in the interval gives an additional independent exact check (`../scripts/verify_bounds.py`). These are finite exclusions, not extrapolations from numerical examples.

### Infinite range $k\ge10000$

Now $r\le22$. We have $A^3\le27k^2$, since $A^6\le64r^3k^3\le729k^4$, and $(M-k)^2=(A+1)^2\le9rk$ by (5) and $rk\ge2$. For a positive integer $n_2$ with $r\le4n_2^2$, the squared width suffices for the square count in Section 6.

For $6\le R\le23$, the following triples $(q,P,g)$, listed in increasing order of $R$, satisfy the forcing lemma:

| $R$ | triples $(q,P,g)$ |
|---|---|
| 6–11 | $(2,8,2),(2,4,1),(3,9,1),(5,5,1),(11,11,1),(2,4,1)$ |
| 12–17 | $(2,16,4),(2,16,3),(2,8,2),(2,4,1),(3,9,2),(3,9,1)$ |
| 18–23 | $(19,19,1),(2,4,1),(5,25,5),(3,27,6),(2,8,2),(2,4,1)$ |

Every comparison prime satisfies $q\le31$, and $s_q\ge3$ since $q^2<10000\le k$. Apply (17) with $C_0=9r$ to any distinct prime $p\mid F$. The bounds $\log(9r)+1<7$, $\ell(q)\le\log31<3.435$, and $\log p>0.6931\ell(p)$ show $s_p<25000$: otherwise the left side in (17) is at least $17327.5\ell(p)$, and the right side is at most $7+17312.4\ell(p)$. The finite reciprocal bound
$$
 \sum_{3\le p\le25000,\ p\text{ prime}}1/p<2.1
$$
is certified by rounding each reciprocal up to a multiple of $10^{-8}$ and checking the integer numerator 207729094. Applying (14) with the exceptional contribution at most $1/3$ gives
$$
 S<R+n_2/2+2.7. \tag{18}
$$

For $R=5$, (2) makes $k$ even and (1) gives $56\mid\binom{k-2}{3}$. The residue argument preceding (15) only needs $2g\le P$, so with $p=2,P=8,g=3$ it gives $2\le k\bmod8\le4$; thus the residue is 2 or 4. Lucas's congruence on the five terms in $F$ gives $2\mid F$ (both residual sums are even). Here $(M-k)^2\le25k$, so (17) with comparison prime 2 and $p\ne2$ gives $s_p<5045$: $\ell(p)=\log p\ge1$ and $\log25+1<5$. Also $s_2\ge14$, because $2^{13}<10000$. There is at most one square exponent, from $A^2\le16k$. The exact reciprocal bound through 5045 is $<1.907$, with rounded numerator 190638782. Consequently
$$
 S\le5+\frac12+\frac14+1.907+\frac1{14}<\frac{31}4. \tag{19}
$$
The finite reciprocal calculations are in `PrimeReciprocal.lean`, and the numerical caps in `LaurentCap.lean`.

It remains to compare these upper bounds with (7). Take $k_0=10000$. For each $R=5,\ldots,23$, choose the listed integer $D$ such that $D\ge1$, $(D-1)^2\ge4rk_0$:
$$
 (D_5,\ldots,D_{23})=(401,449,491,531,567,601,635,665,695,723,751,777,801,827,851,873,897,919,941).
$$
Choose $n_2=1$ for $R=5$, $n_2=2$ for $6\le R\le17$, and $n_2=3$ for $18\le R\le23$. In each case $r\le4n_2^2$. Write the mass target $n/d$ as $31/4$ for $R=5$, and $(10R+5n_2+27)/10$ otherwise. The 19 integer base comparisons are
$$
 \big[k_0^{r+1}(k_0+1-4r)^r\big]^d>
 (r!R!)^d(k_0+D)^n,\qquad (2R-1)d>n. \tag{20}
$$
They are checked by `FiniteBounds.lean`. For $k\ge k_0$, (5) gives $(A k_0)^2\le(D-1)^2k^2$, so $M/k\le(k_0+D)/k_0$. Also
$$
 \frac{k+1-4r}{k}\ge\frac{k_0+1-4r}{k_0},
$$
so (7) lower-bounds $F$ by the base left factor in (20), divided by $r!R!$, times $(k/k_0)^{2R-1}$. Raising to $d$ and using (20) gives $F^d>M^n$. But (13), (18) and (19) imply $F^d\le M^n$. This contradiction finishes $5\le R\le23$. The propagation of (20) is in `SmallGrowth.lean`, the full branch in `SmallArithmetic.lean`.

## 8. All large radii $R\ge24$

There exist two distinct primes $R<p<q\le4R/3$. For the finite range $24\le R\le396$, `FiniteBounds.lean` checks fifteen intervals of $R$, each with fixed witnesses:

| Range | $(p,q)$ | Range | $(p,q)$ |
|---|---|---|---|
| 24–28 | (29,31) | 29–30 | (31,37) |
| 31–36 | (37,41) | 37–42 | (43,47) |
| 43–46 | (47,53) | 47–58 | (59,61) |
| 59–70 | (71,73) | 71–82 | (83,89) |
| 83–106 | (107,109) | 107–136 | (137,139) |
| 137–178 | (179,181) | 179–228 | (229,233) |
| 229–282 | (283,293) | 283–366 | (367,373) |
| 367–396 | (479,487) | | |

For $R\ge397$, Axler [5, Theorem 4, second assertion] gives, for every real $x>1$, a prime in
$$
 (x,x(1+198.2/(\log x)^4)]. \tag{21}
$$
Apply this at $x=R$ and $x=1.17R$. The checked logarithmic inequalities $\log397>5.9$, $\log(1.17\cdot397)>6.14$ show the first prime is less than $1.17R$ and the second at most $4R/3$. The use of (21), not its proof, is formalized in `AxlerPair.lean`. Both primes divide $F$ by the forcing lemma.

First prove $k>R^4/2$. From (2), $p^2<q^2<k$, and from (5), $(M-k)^2\le9rk<k^2$, so $M<2k$. If $k\le R^4/2$, then $M<R^4$. Since $p,q>R$, the only possible localized powers are their cubes. But
$$
 q^3-p^3>3p^2,\qquad M-k\le3\sqrt{rk}<3\sqrt{rp^3}<3p^2,
$$
contradicting localization of both cubes. This proves the claimed lower bound, and also gives $A^3\le27k^2$ by squaring and using $A^2\le4rk$, $64r^3\le729k$. Thus the gcd condition for (14) holds.

Every prime divisor of $F$ has a distinct comparison prime among $p,q$. With $C_0=9r$, (17) is applicable, and gives $s_p<9000\log R$ for every prime divisor (here the subscript denotes an arbitrary prime). For clarity, set $h_R=\log R\ge3$. Since the comparison prime lies in $(R,4R/3]$, its modified height is at most $h_R+1/3$, and $\log(9r)+1\le h_R+4$. The right side in (17) is at most $\ell(p)(5041h_R+1684)\le6000h_R\ell(p)$, while $\ell(p)\le(3/2)\log p$. These estimates give the cap.

Let $N=\lfloor9000\log R\rfloor$, and take $n_2=\lfloor(\lfloor\sqrt r\rfloor+2)/2\rfloor$. Then $r\le4n_2^2$ and $n_2\le\sqrt R/2+1$. Enlarge the odd prime reciprocal sum to the odd integers $2j+1$, $1\le j<N$, and telescope
$$
 \frac1{2j+1}\le\frac{\log(j+1)-\log j}{2}.
$$
Together with (14) this yields
$$
 S\le R+\frac{\sqrt R}{4}+\frac34+\frac12\log(9000\log R)<\frac75R. \tag{22}
$$
The last strict inequality needs no asymptotic estimate: use $\sqrt R\le R/4$, $\log R\le3+R/24$, $\log9000<10$, and $\log\log R\le\log R-1$ for $R\ge24$. The left side is at most $R+R/12+6.75<7R/5$.

For the lower bound put $h=\log k$. Since $k>R^4/2$ and $R\ge24$, we have $h>(15/4)\log R>11$. Also $x=(4r-1)/k<8/R^3<1/2$, so $r\log(1-x)>-16/R^2$. Using $r!R!\le R^{2R-1}$ in (7) gives
$$
 \log F\ge(2R-1)(h-\log R)+r\log(1-x)
 >(2R-1)\frac{11}{15}h-\frac{16}{R^2}. \tag{23}
$$
Because $k>R^4/2$, the width bound $(M-k)^2\le9rk$ also implies $M-k\le k/R$. Hence $\log M\le h+1/R$. Combining (13) with (22),
$$
 \log F<\frac75Rh+\frac75.
$$
This contradicts (23), since $(R-11)h/15>7/5+16/R^2$ for $R\ge24$ and $h>11$. The analytic and arithmetic assemblies are `HarmonicOdd.lean`, `LargeMass.lean`, and `LargeAssembly.lean`. There is no upper cutoff on $R$ or $k$ in this argument.

Sections 2–8 exclude all nontrivial balanced β$(R)$ families with $R\ge2$.

## 9. The odd-graph consequence

The odd graph $O_k$ has vertices the $(k-1)$-subsets of a $(2k-1)$-set $W$, with adjacency given by disjointness. For vertices $X,Y$, with $t=|X\cap Y|$, the literal graph distance is
$$
 d_O(X,Y)=\min\{2(k-1-t),2t+1\}. \tag{24}
$$
A two-step walk is possible exactly when the Johnson distance is at most one: two vertices have a common disjoint $(k-1)$-set precisely in that case. Induction constructs an even walk of length $2j$ exactly when $k-1-t\le j$; an odd walk of length $2j+1$ exists exactly when $t\le j$, by first choosing a vertex disjoint from $X$ and containing $Y\setminus X$. This proves (24), including the walk-to-distance equivalence. In particular the diameter is at most $k-1$.

Suppose a perfect radius-$e$ code has at least two centers. Distinct centers have graph distance at least $2e+1$, for otherwise a midpoint of a shortest walk is covered by both. Adjoin a new point $*$ to $W$, obtaining $U$ of size $2k$. Lift every code center $C$ to the complementary pair $C\cup\{*\}$, $U\setminus(C\cup\{*\})$. For a lifted vertex $X\cup\{*\}$, the Johnson distances to these two centers are respectively $k-1-|X\cap C|$ and $|X\cap C|+1$.

**Odd radius $e=2R-1$, $R\ge2$.** Separation by $4R-1$ in (24) implies distance at least $2R$ between any distinct lifted blocks, including the complementary pair for a single center (since $k\ge4R$). Every $(k-1)$-set not containing $*$ is covered by a unique lifted block exactly when its original odd-graph vertex is covered. For all lower sets there is at most one covering lifted block by separation. The odd-graph ball size is
$$
 \sum_{j=0}^{R-1}\binom{k-1}{j}\left[\binom{k}{j}+\binom{k}{j+1}\right]=F,
$$
by (24), the two sides of the ball condition being disjoint. The code has $\binom{2k-1}{k-1}/F$ centers, so the lifted family has twice as many and covers exactly $\binom{2k}{k-1}$ of the lower sets, counting by $\Psi=kF/(k+1)$. Hence all lower sets are covered. Two distinct lifted blocks containing $*$ have positive intersection. This is a nontrivial balanced β$(R)$ family, impossible by the theorem. The odd-radius reduction is in `Distance.lean` and `LiftOdd.lean`; no complement-closure hypothesis on the original code or on the β-design was required in the nonexistence proof.

**Even radius $e=2j$, $j\ge1$.** The same complementary lift takes the even-ball condition in (24) to the union of ordinary Johnson balls of radius $j$ about the two lifts. In this case separation and diameter give $k\ge4j+2$. The two orientations of a single center cannot both be within distance $j$, since their distances sum to $k>2j$. A covering center is unique in the odd graph, so the lifted family is an ordinary perfect radius-$j$ Johnson code in $J(2k,k)$. It has at least four centers. The nontrivial range of Etzion–Zhang–Zhong [3, Theorem 1.1] applies ($1\le j<k$, $k\ne2j+1$) and rules it out. This even-radius result is a consequence of their theorem, not a new exclusion of ordinary Johnson perfect codes. `LiftEven.lean` proves the reduction with the public preprint theorem as the explicit premise `EZJohnsonNoNontrivial`.

Thus Godsil's question [6, §9, penultimate paragraph, p. 13] has a negative answer to the existence of nontrivial perfect codes for every radius $e\ge2$, using the odd-radius exclusion and the known even-radius consequence of [3]. Single-center codes and radius 1 are outside this statement. The odd cases $e\equiv3\pmod8$ were already covered by Noda's balanced-design exclusion [1,2]. Smith (1980), *Perfect codes in graphs O_k and L(O_k)*, Glasgow Mathematical Journal 21, 169–172, had already excluded radius four, as Godsil notes.

## 10. Formalization and references

The literal hypotheses are in `Puncture.lean` (`Beta`, `Nontrivial`, `PerfectOdd`) and `LiftEven.lean` (`PerfectOddRadius`, `PerfectJohnson`). The assembled statements in `main.lean` are `BalancedBeta.beta_nonexistence`, `BalancedBeta.bannai_noda_problem_three`, `BalancedBeta.odd_graph_odd_radius_nonexistence`, and `BalancedBeta.godsil_odd_graph_no_nontrivial_perfect`. The first three take `Laurent` and `Axler` as arguments, whose exact propositions are (16) and (21). The last also takes `EZJohnsonNoNontrivial`, the ordinary Johnson statement of [3] in its applicable nontrivial range. These are mathematical references, **not** Lean axioms. The checked source build uses only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` with the repository-pinned Lean 4.36.0 and Mathlib; the exact checks are recorded in verification.md. Finite certificates use kernel computation (`decide`) or exact normalization; auxiliary Python checks are independent arithmetic checks, not assumptions of the theorem. No human peer review is claimed.

1. E. Bannai and R. Noda, *Some bounds for the number of blocks III*, Discrete Mathematics **339** (2016), 2313–2328, [DOI 10.1016/j.disc.2016.03.020](https://doi.org/10.1016/j.disc.2016.03.020); [arXiv:1404.3821v2](https://arxiv.org/abs/1404.3821v2), Definition 1 / (1.3), Remark (1), and §6, Problem 3 (preprint p. 21).
2. R. Noda, *Some Bounds for the Number of Blocks*, European Journal of Combinatorics **22** (2001), 91–94, [DOI 10.1006/eujc.2000.0424](https://doi.org/10.1006/eujc.2000.0424). The prior exclusion for $R\equiv2\pmod4$ is explicitly recorded in [1, §6]; the full text of this earlier article was not available in the priority check.
3. T. Etzion, X. Zhang and W. Zhong, *There Are No Nontrivial Perfect Codes in the Johnson Scheme*, [arXiv:2609.23128v5](https://arxiv.org/abs/2609.23128v5), Theorem 1.1, Lemma 4.4, and Propositions 6.1–6.2. Theorem 1.1 is the public preprint ordinary perfect-code input for the even-radius reduction; Lemma 4.4 supplies the precedent for our localization argument; Propositions 6.1–6.2 state the analytic estimates used in their prime-power method.
4. M. Laurent, *Linear forms in two logarithms and interpolation determinants II*, Acta Arithmetica **133** (2008), 325–348, [DOI 10.4064/aa133-4-3](https://doi.org/10.4064/aa133-4-3), Corollary 2 and Table 1 (p. 328), row $m=10$, $C_2=25.2$.
5. C. Axler, *New Estimates for Some Functions Defined over Primes*, INTEGERS **18** (2018), A52, [article PDF](https://math.colgate.edu/~integers/s52/s52.pdf), Theorem 4 (second assertion, p. 4).
6. C. D. Godsil, *Problems in Algebraic Combinatorics*, Electronic Journal of Combinatorics **2** (1995), F1, [DOI 10.37236/1224](https://doi.org/10.37236/1224), §9, penultimate paragraph (printed p. 13).
