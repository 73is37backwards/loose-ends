# Proof of the weighted Hardy bound and the counterexample

## Statement

Let $\Omega$ be a nonempty proper open subset of $\mathbb R^n$ and set $d(x)=\mathrm{dist}(x,\mathbb R^n\mathbin{\backslash}\Omega)$ for $x\in\Omega$. This equals the distance to the frontier: a segment to a nearest complementary point must first meet the frontier. For real $p\ge1$ put

$$
c_p(2,\Omega)=\inf_{0\ne u\in C_c^1(\Omega)}
 \frac{\int_\Omega d^{p-2}|\nabla u|^p\,\mathrm dx}
 {\int_\Omega d^{-2}|u|^p\,\mathrm dx}.
$$

In [Avkhadiev’s book, (7.13), Problem 8, p. 308](https://shelly.kpfu.ru/e-ksu/docs/F_527803482/K_2_Avkhasiev.pdf#page=308), the proposed universal upper bound on domains in dimension $n\ge3$ is $((n-2)/p)^p$. The problem also appears in [Avkhadiev’s 2021 survey](https://doi.org/10.1007/s13324-021-00568-3); the book credits Shafigullin. The range $1\le p\le(n+1)/2$ is proved in [Yessirkegenov, Corollary 6.6 and Remark 6.7](https://arxiv.org/html/2612.37951v1), which identifies the remaining general exponent range.

**Theorem 1**. For every integer $n\ge4$, every real $p\ge1$, and every nonempty proper open set $\Omega\subset\mathbb R^n$,

$$
c_p(2,\Omega)\le ((n-2)/p)^p.
$$

The bound is sharp, with equality for the punctured space $\mathbb R^n\mathbin{\backslash}\{0\}$.

**Theorem 2**. There is a single nonempty proper path-connected open set $\Omega\subset\mathbb R^3$ such that, for every real $p\ge2^{640}$,

$$
c_p(2,\Omega)^{1/p}\ge \frac1{p(1-2^{-24})}>\frac1p.
$$

The complementary set is the union of translates of a compact attractor of finitely many similarities having rational coefficients.

Theorem 2 refutes the proposed universal bound, whereas Theorem 1 proves the full higher-dimensional assertion. In dimension three, the earlier positive range is $1\le p\le2$. The interval $2<p<2^{640}$ is not settled by these theorems, in particular $p=3$. The positive proof uses a distance profile with a pointwise gradient estimate. The counterexample uses a strict saving in quasihyperbolic length, then repeats the geometric template to form a branching construction. The construction is finite in its description, not polyhedral in its limiting boundary. Its exponent threshold is deliberately conservative.

## Positive result in dimensions at least four

Fix $y\notin\Omega$, and write $r(x)=|x-y|$, $t=d/r\in(0,1]$. Define the positive locally Lipschitz profile

$$
U=\bigl[d^2r^{4-n}(r+d)^{-4}\bigr]^{1/p}.
$$

Both distance functions have gradient norm at most one almost everywhere, by Rademacher’s theorem. Put $A(t)=2(1-t)/(1+t)\ge0$. Logarithmic differentiation gives

$$
pd\nabla\log U=A(t)\nabla d-(A(t)+n-2)t\nabla r.
$$

Consequently,

$$
pd|\nabla\log U|\le A(t)+(A(t)+n-2)t
 =2(1-t)+(n-2)t\le n-2.
$$

Writing $K=(n-2)/p$, we obtain $d|\nabla U|\le KU$ almost everywhere. The weighted mass is

$$
w=d^{-2}U^p=r^{-n}(1+t)^{-4}\le r^{-n}.
$$

### Radial cutoffs

For $L\ge1$ set $\chi_L=\max(0,\min(1,2-|\log r|/L))$. It is one on $e^{-L}\le r\le e^L$, zero outside $e^{-2L}<r<e^{2L}$, and $|\nabla\chi_L|\le1/(Lr)$ almost everywhere. Let

$$
M_L=\int_\Omega\chi_L^pw\,\mathrm dx,\qquad
 O_L=\int_{\Omega\cap\{e^{-2L}<r<e^{2L}\}}w\,\mathrm dx.
$$

Polar integration gives $O_L\le4|\mathbb S^{n-1}| L$. A fixed closed ball of positive radius contained in $\Omega$, on which eventually $\chi_L=1$, shows $M_L\ge m_0>0$ for large $L$. By the product rule, $d\le r$, and Minkowski in $L^p(\Omega,d^{-2}\,\mathrm dx)$,

$$
\left(\int_\Omega d^{p-2}|\nabla(\chi_LU)|^p\,\mathrm dx\right)^{1/p}
 \le KM_L^{1/p}+L^{-1}O_L^{1/p}.\tag{1}
$$

For $p>1$ the last term is $o(1)$. For $p=1$, if $\int_\Omega w<\infty$, it is also $o(1)$; otherwise $M_L\to\infty$ by monotone convergence and $L^{-1}O_L$ is uniformly bounded. In every case the error divided by $M_L^{1/p}$ tends to zero.

### Boundary truncation and admissibility

Fix $L$. Define the Lipschitz cutoff $\eta_\epsilon(d)=\max(0,\min(1,d/\epsilon-1))$ for $\epsilon>0$. The function $v_\epsilon=\chi_LU\eta_\epsilon$ is Lipschitz with compact support in $\Omega$, because the fixed radial annulus and $d\ge\epsilon$ on its support bound all factors away from their singularities. The weighted masses converge to $M_L$ by dominated convergence. The energy of $\eta_\epsilon\nabla(\chi_LU)$ converges to that of $\nabla(\chi_LU)$; the latter is finite by (1). Since $d|\nabla\eta_\epsilon|\le2$ almost everywhere on the transition region, the $p$th power of the extra weighted gradient norm is at most

$$
2^p\int_{\Omega\cap\{d<2\epsilon\}}\chi_L^pw\,\mathrm dx\longrightarrow0.
$$

Thus the weighted gradient norm converges by the triangle inequality. Every $v_\epsilon$ can be approximated in $W^{1,p}$ by zero extension and ordinary smooth compactly supported convolution, using radii smaller than its distance to the complement. The supports lie in a common compact subset of $\Omega$ where the weights are bounded above and below by positive constants, so both weighted norms and the quotient converge. This holds also for $p=1$. Passing to these admissible smooth tests, then $\epsilon\downarrow0$, then $L\to\infty$ in (1) proves the upper bound.

For sharpness on $\Omega=\mathbb R^n\mathbin{\backslash}\{0\}$, use $d=r=|x|$. Integrate the divergence of $x/|x|^2$ against $|u|^p$, and apply Hölder:

$$
(n-2)\int \frac{|u|^p}{r^2}
 \le p\int\frac{|u|^{p-1}|\nabla u|}{r}
 \le p\left(\int r^{p-2}|\nabla u|^p\right)^{1/p}
        \left(\int\frac{|u|^p}{r^2}\right)^{1-1/p}.
$$

For $p=1$ the absolute value has gradient norm at most $|\nabla u|$ almost everywhere, and the same integration by parts applies. Rearrangement gives the classical opposite inequality, also recorded in [Yessirkegenov, Corollary 6.6](https://arxiv.org/html/2612.37951v1). This proves Theorem 1.

## The finite geometric template

Let $Q=[-1,1]^2$, $P=Q\times[-1,0]$, $e_3=(0,0,1)$, and choose

$$
\begin{gathered}
 c=3/5,\qquad R=4/5,\qquad O=ce_3,\qquad H=2^{12},
 \\
 \lambda=2^{-256},\qquad b=\lambda H,\qquad
 \gamma=2^{-20},\qquad \eta=2^{-22},\qquad a=1/64.
\end{gathered}
$$

Here $c^2+R^2=1$. The lower cap of the unit sphere centered at $O$ has area $2\pi(1-c)$ and horizontal footprint of area $\pi R^2$; their ratio is $2/(1+c)=5/4$.

For all $t\in2^{-26}\mathbb Z^2$ with $|t|\le1/2$, take the downward unit normal

$$
n(t)=\frac{(2t_1,2t_2,|t|^2-1)}{1+|t|^2}.
$$

Write $n=(n',-q_n)$, so $q_n\ge3/5$. These rational normals form an $\eta$-net on the spherical cap $-u_3\ge c$, $|u|=1$: the inverse stereographic coordinate is $t=u'/(1-u_3)$, and the differential of $n(t)$ has operator norm $2/(1+|t|^2)\le2$. Rounding coordinates toward zero keeps $|t|\le1/2$ and changes the normal by at most $2\sqrt2\,2^{-26}<\eta$.

Intersect the associated open half-spaces and add the upper half-space:

$$
B=\bigcap_n\{X:n\cdot(X-O)<1\},\qquad U=B\cup\{z>0\}.
$$

Thus $U$ is the strict epigraph of the continuous piecewise-affine graph

$$
h(x)=\min\left(0,\ \max_n\left[c+\frac{n'\cdot x-1}{q_n}\right]\right).
$$

In particular $U^c\subset\{z\le0\}$, the open unit ball about $O$ lies in $B$, and $h\ge-2/5$ by the normal $n=-e_3$.

The depression $\{x:h(x)<0\}$ lies inside the disk $|x|<R+3\eta<1$. Indeed, for a unit horizontal vector $e$, approximate $n_0=(Re,-c)$ with a net normal $n$. At $X=((R+3\eta)e,0)$,

$$
n\cdot(X-O)\ge1+3R\eta-\eta\sqrt{(R+3\eta)^2+c^2}>1.
$$

Moreover $n'\cdot e\ge R-\eta>0$. Hence $h(se)=0$ for every $s\ge R+3\eta$.

### Rational placement of child prisms

Let $\mathcal A$ be the finite line arrangement in the horizontal plane consisting of all nontrivial equality lines between the affine functions of the graph, all their zero lines, and the four edge lines of $Q$. An affine function identically zero contributes no line; the constant graph plane is handled separately. There are fewer than $2^{54}$ normals, and fewer than $2^{110}$ lines.

On each spherical-template graph facet with normal $n$, put $Y_n=O+n$. Points of its supporting plane are $Y_n+v$ with $v\perp n$. (This includes a facet with $n=-e_3$, if present, which is treated as a spherical-template facet rather than a top-plane facet.) Choose a rational orthogonal matrix mapping $e_3$ to $-n$, for example the Householder reflection with vector $e_3+n$ when it is nonzero, and the identity otherwise. Use its first two columns as an orthonormal frame for the supporting plane. With origin $Y_n$, take the square lattice of spacing $2(1+\gamma)\lambda$ in that plane. Use the standard horizontal frame on the top plane $z=0$, with origin zero.

Retain a lattice center $Y_i$ only if it lies on the indicated graph facet with horizontal projection in $Q$, at horizontal distance at least $100H\lambda$ from every line of $\mathcal A$. On a spherical-template facet also require $|Y_i-Y_n|\le4\eta$. These tests are finite and rational (squared distances may be used). Let $S_i$ be the similarity with scale $\lambda$, translation $Y_i$, and the selected orthogonal frame; for top-plane centers its frame is the identity.

We have

$$
S_i(P)\subset P\cap U^c,\qquad
 \mathrm{dist}(S_i(P),S_j(P))\ge2\gamma\lambda\quad(i\ne j).\tag{2}
$$

Indeed, every point of the child prism is within $\sqrt3\lambda<2\lambda$ of its center. Its horizontal projection therefore cannot cross any arrangement line; the active facet is unchanged and the projection stays in $Q$. In the local frame it is on or below the facet. Also its height is at least $-2/5-2\lambda>-1$ and at most zero. On the same facet the two tangent squares are separated in a lattice coordinate by at least $2\gamma\lambda$. On distinct facets (including the top plane), the two centers must lie on opposite sides of some arrangement line, so their horizontal separation is at least $200H\lambda$; subtracting $4\lambda$ exceeds $2\gamma\lambda$. The same frame is used for every center on a fixed facet.

## Local paths and the branching surplus

For a rectifiable path in an open set $V$ write its quasihyperbolic length as $\int\mathrm{dist}(x,V^c)^{-1}\,\mathrm ds$. Set $o=He_3$ and $l=\log(1/\lambda)$. We now construct paths in $U$ from $o$ to each $S_i(o)$ of length at most

$$
L_i=\begin{cases}
 l+2^{-20},&\text{top plane},\\
 l+\log(5/4)+2^{-20},&\text{spherical-template facet with }q_n>4/5,\\
 l+\log(5/4)+2^{-20}-2^{-10},&\text{spherical-template facet with }q_n\le4/5.
 \end{cases}\tag{3}
$$

All $L_i$ lie in $[l,180)$.

**Vertical segment.**

If $z\ge c$ and $X\in U^c$, then $|X-O|\ge1$ and $X_3\le0$. Expanding the norm,

$$
|X-ze_3|^2\ge1+z^2-c^2+2(c-z)X_3\ge R^2+z^2.
$$

The vertical path from $o$ to $O$ therefore costs at most

$$
\int_c^H\frac{\,\mathrm dz}{\sqrt{R^2+z^2}}
 =\log\frac{H+\sqrt{H^2+R^2}}{1+c}
 \le\log H+\log(5/4)+H^{-2}.
$$

**Radial segment with a bounded tangential displacement.**

For a spherical-template center $Y=O+n+v$, the child anchor is $Y-bn$. The ball centered there of radius $b$ lies in $B$: its horizontal projection is within $2b<100H\lambda$ of the center projection, so the same affine function dominates throughout, and the ball lies strictly in the inward half-space of that facet. For $\beta=0$ or $a$, the ball centered at $O+\beta n$ with radius $1-\beta$ also lies in $B$. Convexity yields interpolated balls along the joining segment, with radii varying linearly between $1-\beta$ and $b$. Hence the quasihyperbolic length bound is

$$
\frac{\sqrt{(1-\beta-b)^2+|v|^2}}{1-\beta-b}
 \log\frac{1-\beta}{b}.
$$

Using $1-\beta-b>1/2$, $|v|\le4\eta$, $\sqrt{1+s^2}\le1+s^2/2$, and the logarithm bound $\log((1-\beta)/b)<256$, the excess over the logarithm is at most $2(4\eta)^2\cdot256=2^{-31}$. With $\beta=0$, the vertical and radial bounds give the second row of (3), since $H^{-2}+2^{-31}<2^{-20}$.

**Strict saving by a chord.**

For $q_n\le4/5$, replace the last vertical piece and first radial piece by the chord from $O+ae_3$ to $O+an$. Its length is $a\sqrt{2+2q_n}\le1.9a$ and it lies at distance at least $1-a$ from $U^c$, by the unit ball around $O$. In the vertical upper bound the omitted contribution is at least $\log(1+a)$, because $\sqrt{R^2+(c+t)^2}\le1+t$. The radial logarithm decreases by $-\log(1-a)$. Thus the gain, relative to the sum of the preceding upper estimates, is at least

$$
\log\frac{1+a}{1-a}-\frac{1.9a}{1-a}
 \ge2a-\frac{1.9a}{1-a}
 =\frac{11}{10080}>2^{-10}.
$$

Here $\log((1+a)/(1-a))\ge2a$ follows by integrating $2/(1-t^2)$ from $0$ to $a$. The same uniform tangential-error bound applies. This proves the third row.

**Top plane.**

Go from $o$ in a straight line to height $H/2$ above the center, then descend vertically to $Y+be_3$. The model contains the upper half-space. The first segment costs at most $\sqrt{1+4|Y|^2/H^2}\log2$, the second costs $\log(H/(2b))$. Since $|Y|^2\le2$, the excess is at most $4\log2/H^2<2^{-20}$. This proves the first row. All the displayed paths lie in the ball of radius $H+2$ centered at zero.

### An effective branching certificate

Put

$$
Z=\sum_i\lambda e^{-L_i}=\lambda^2\sum_i e^{-(L_i-l)}.
$$

We claim that

$$
Z>1+2^{-13}.\tag{4}
$$

Radial projection from $O$ of the spherical-template part of the graph onto the unit sphere is area nonincreasing: on a plane tangent to the sphere, the area Jacobian at $O+ru$ is $|n\cdot u|/r^2\le1$. For a unit direction $u$ with $-u_3\ge c$, the polyhedral boundary is met at radius

$$
r=\frac1{\max_n n\cdot u}\le (1-\eta^2/2)^{-1}\le1+\eta^2.
$$

The active normal $n$ has $|ru-n|=\sqrt{r^2-1}\le2\eta$. The point $O+ru$ lies below the top plane and projects inside $Q$, since $r|u'|\le(1+\eta^2)R<1$. The rim and tied facets do not affect area. It follows that eligible spherical-template area, before clearance testing, is at least $2\pi(1-c)=0.8\pi$. Directions with $3/5\le-u_3\le3/4$ give at least $0.3\pi$ of that area on good facets, because the active normal satisfies $|n-u|\le\eta$ and hence $q_n\le3/4+\eta<4/5$. The spherical areas follow from the elementary surface-area element $2\pi\,\mathrm du_3$ for a horizontal spherical band. The eligible top-plane area is at least $4-\pi(R+3\eta)^2$ by the footprint bound.

Delete the strips of half-width $110H\lambda$ about every arrangement line. A strip of half-width $w$ intersects $Q$ in area at most $8w$ (integrate cross-sections of length less than $4$). The graph area factor over $Q$ is at most $5/3$, as each spherical-template facet has $q_n\ge3/5$. Thus the total discarded graph area is less than

$$
(5/3)\,8\,110H\lambda\,2^{110}<2^{-100}.
$$

Every remaining point in the regions just counted lies in a lattice cell whose center passes the tests: the nearest center is within $\sqrt2(1+\gamma)\lambda<2\lambda$, preserving the facet and clearance, and in the spherical regions preserving the displacement threshold $4\eta$. The area of a cell is $4(1+\gamma)^2\lambda^2$. Cell areas bound the total counted area even if cells intersect the strips or extend outside the regions. Weight the top-plane area by $1$, the ordinary spherical area by $4/5$, and the good part by the additional factor $e^{2^{-10}}\ge1+2^{-10}$. Each combined weight is at most $1$ (including the good part, since $(4/5)e^{2^{-10}}<1$). The weighted strip loss is therefore bounded by the unweighted loss. This gives

$$
\begin{aligned}
 Z\ge \frac{e^{-2^{-20}}}{4(1+\gamma)^2}
 \big[&4-\pi(R+3\eta)^2+(4/5)(0.8\pi)\\
 &+(4/5)(0.3\pi)2^{-10}-2^{-100}\big].
\end{aligned}
$$

In particular there is at least one child. The leading area terms cancel because $R^2=16/25$. Applying $3<\pi<4$ and $e^{-t}\ge1-t$, the rational lower bound on $Z-1$ is

$$
\frac{(1-\gamma)\left[4-4((R+3\eta)^2-R^2)
  +(4/5)(3/10)3\cdot2^{-10}-2^{-100}\right]}
 {4(1+\gamma)^2}-1>2^{-13}.
$$

The final inequality can be checked by multiplying the positive denominators, using $R=4/5$, $\eta=2^{-22}$ and $\gamma=2^{-20}$. This proves (4).

## The complete fractal domain

Let the finite family be indexed by $i\in I$. For a word $w=i_1\cdots i_j$, write $S_w=S_{i_1}\circ\cdots\circ S_{i_j}$ and $s_w=\lambda^j$, including the empty word with identity map and scale one. By (2), the nonempty compact sets $\bigcup_{|w|=j}S_w(P)$ form a decreasing sequence. Their intersection is a nonempty compact set $F$, and disjointness of the first-level prisms implies $F=\bigcup_i S_i(F)$. In particular every prism $S_w(P)$ meets $F$. This constructs the attractor without an additional existence theorem.

Set $\Lambda=2^{20}\mathbb Z^3$, $K=\bigcup_{v\in\Lambda}(F+v)$ and $\Omega=\mathbb R^3\mathbin{\backslash} K$. The periodic union is locally finite and closed. It is nonempty and proper; for example $He_3$ lies outside it. All anchors will be indexed by a periodic root $v\in\Lambda$ and a finite word $w$; denote them by $z_w=v+S_w(o)$ and suppress the root index in formulas. Child anchors are indexed by $wi$ in the same root. Let $k$ be the quasihyperbolic path distance (temporarily defined as $+\infty$ when there is no path) and $d(x)=\mathrm{dist}(x,K)$ in $\Omega$.

**Lemma 1**. The modeled paths from each anchor to its children survive in $\Omega$, and

$$
Hs_w\le d(z_w)\le(H+3)s_w,\qquad k(z_w,z_{wi})\le L_i.\tag{5}
$$

On the central-axis path from $\theta e_3$ to $o$, for every $0<\theta<H$, the normalized global clearance at height $z$ is at least $z$.

*Proof.*  Normalize a parent prism $v+S_w(P)$ by its inverse similarity. Its own attractor lies in $U^c$ by (2). If $w$ is nonempty, prisms of siblings from the same immediate-parent facet have the same frame and plane. In these normalized coordinates they are below the plane $z=0$, with projections disjoint from $Q$ by the tangent-square separation. The depression has footprint strictly inside $Q$, so these prisms also lie in $U^c$.

Siblings from another immediate-parent facet are separated horizontally by at least $200H\lambda$ at that scale; after normalization their centers are at distance at least $200H$, and the prisms are within $\sqrt3$ of their centers. Prisms diverging at an earlier ancestor are at distance at least $2\gamma/\lambda$ from the normalized parent prism; periodic copies outside the root are even farther. Every modeled path is within radius $H+2$ of zero. The model clearance along it is at most $H+3$: the point $(0,0,-1)$ belongs to $U^c$. Hence these remote pieces cannot lower the model clearance. The global normalized clearance is consequently at least the model clearance on all the specified paths. The endpoint $o$ has model clearance at least $H$ because $U$ contains the upper half-space. The upper endpoint bound follows from a point of the attractor in the normalized $P$, all points of which have norm at most $\sqrt3$. Scaling a path leaves its quasihyperbolic length unchanged. This gives (5) and the assertion for the central-axis path, whose model clearance at height $z>0$ is at least $z$. *End of proof.*

### A uniform covering radius

Define

$$
\theta=2^{-30},\qquad \ell=\lambda^2=2^{-512},\qquad
 \sigma=\gamma\ell/16=2^{-536},\qquad D=2^{580}.
$$

We claim that $\Omega$ is connected, and every $x\in\Omega$ has an anchor within quasihyperbolic path length $D$.

First suppose $d(x)<\theta$. Choose a nearest point of the actual closed set $K$ to $x$ (not just a nearest covering prism). Choose its generation $j$ so that

$$
\theta\lambda\le d(x)/\lambda^j<\theta .
$$

Such a nonnegative integer $j$ exists by the consecutive geometric intervals. Normalize its generation-$j$ prism to $P$. Distinct prisms at generation $j$ are separated by at least $2\gamma\lambda^j$: the first differing child yields (2) at its own scale, which is at least $\lambda^j$. The normalized $x$ lies within $\theta$ of $P$ and outside any other generation-$j$ prism.

Cover the normalized attractor in $P$ by its depth-two prisms, each of scale $\ell$, and enlarge each of these by $\sigma$ in its own box coordinates (each interval in the rotated Euclidean box is extended at both ends by $\sigma$). These enlarged boxes are pairwise disjoint since their Euclidean expansion is at most $\sqrt3\sigma$ and the original separation is at least $2\gamma\ell$. They have diameter at most $3\ell+2\sqrt3\sigma$. Each original prism contains an attractor point, so every point in an enlarged box is within $4\ell$ of the attractor. The endpoints $x$ (in normalized coordinates) and $\theta e_3$ therefore lie outside the enlarged boxes: the former has distance at least $\theta\lambda>4\ell$ from the normalized global complement; the latter has distance at least $\theta$ by Lemma 1.

Join these endpoints by a segment. Replace each portion lying inside an enlarged box by a path on its boundary between the entry and exit points. Such a boundary path uses at most four segments via corners, each of length at most the box diameter: from an entry or exit face one may join a vertex in that face, and two vertices can be joined in at most two segments lying in faces. Tangential contacts need no detour. The modified path stays outside the interiors of the enlarged boxes, hence at distance at least $\sigma$ from the original prisms. The original segment lies in the convex $\theta$-neighborhood of $P$, and all the detours lie within $\sqrt3\sigma$ of $P$. Other generation-$j$ prisms consequently remain at distance at least $2\gamma-\theta>\sigma$. The path has global normalized clearance at least $\sigma$.

If instead $d(x)\ge\theta$, choose a nearest periodic grid center $v$ and join $x$ to $v+\theta e_3$ by a segment, detouring as above around all enlarged depth-two prisms from all periodic copies. The enlarged prisms are locally finite and pairwise disjoint, and the endpoints are again outside them. The resulting path has global clearance at least $\sigma$. In both cases the original segment has length at most $2^{24}$, the near case being measured in normalized coordinates.

For the length bound, split the original segment into at most $2^{25}/\ell$ subsegments of length at most $\ell$. Every enlarged box intersecting one such subsegment is contained in the cube centered at its initial endpoint with side $10\ell$, since its diameter is at most $3\ell+2\sqrt3\sigma$ and its distance from that endpoint is at most $\ell$. The original prisms in this cube are disjoint, each of volume $4\ell^3$; there can be at most $250<432$ of them. The boundary route in any box costs less than $20\ell$ in ordinary Euclidean length. Thus the modified path has length less than

$$
2^{24}+(2^{25}/\ell)\cdot432\cdot20\ell<2^{40}.
$$

Its quasihyperbolic length is less than $2^{40}/\sigma=2^{576}$. Follow it by the normalized central-axis ascent from $\theta e_3$ to $o$, of cost at most $\log(H/\theta)<30$. The resulting cost is less than $D$.

In particular every point joins an anchor, and each child anchor joins its parent. All periodic root anchors also join one another: connect the points $v+\theta e_3$ and $v'+\theta e_3$ by a finite segment and use the same locally finite detours at depth two, followed by their central-axis ascents. No uniform bound is required for these root-to-root connections. Hence $\Omega$ is path connected.

### Weighted volumes and overlap

Write $B_k(x,T)=\{y:k(x,y)<T\}$ and $\mathrm d\mu=d^{-2}\mathrm dx$. Two elementary inequalities along paths are

$$
|\log d(x)-\log d(y)|\le k(x,y),\qquad
 |x-y|\le d(x)(e^{k(x,y)}-1).
$$

They follow by integrating along a path parametrized by Euclidean arclength: $d$ is 1-Lipschitz, $|(\log d)'|\le1/d$, and the path length $r$ costs at least $\int_0^r(d(x)+t)^{-1}\,\mathrm dt$.

For an anchor ball of radius $T\ge180$, the volume estimate is

$$
\mu(B_k(z_w,T))\le (4\pi/3)d(z_w)e^{5T}
 \le (4\pi/3)(H+3)s_w e^{5T}< e^{6T}s_w .\tag{6}
$$

Indeed, on that ball the clearance is at least $d(z_w)e^{-T}$ and its Euclidean radius is at most $d(z_w)e^T$.

To bound multiplicities, fix $x\in\Omega$ and count anchors with $x\in B_k(z_w,T)$. From (5),

$$
\frac{d(x)e^{-T}}{H+3}\le s_w\le\frac{d(x)e^T}{H}.
$$

Their full prisms lie in the Euclidean ball about $x$ of radius $3d(x)e^T$: the anchor-to-prism distance is at most $(H+\sqrt3)s_w$, while the anchor-to-$x$ distance is at most $d(x)(e^T-1)$. For any fixed generation the prisms are disjoint and each contains a Euclidean ball of radius $s_w/2$. Volume packing bounds the count at that generation by $(6(H+3)e^{2T})^3$. The number of possible generations is at most $2+(2T+\log(1+3/H))/l$. Consequently

$$
\sum_w\mathbf 1_{B_k(z_w,T)}(x)
 \le \left(2+\frac{2T+\log(1+3/H)}l\right)
 (6(H+3)e^{2T})^3<e^{20T}\quad(T\ge180).\tag{7}
$$

For the last inequality, $l>1$, $6(H+3)<2^{15}$ and $\log(1+3/H)<1$ give an upper bound $(3+2T)2^{45}e^{6T}<e^{20T}$. These counts include all periodic roots.

## An effective contraction on the tree

Define the probability weights and mean length by

$$
\pi_i=\frac{\lambda e^{-L_i}}Z,\qquad
 \overline L=\sum_i\pi_i L_i.
$$

For a real sequence $V$ on the anchors, use the norm $\left\lVert V\right\rVert_{p,s}^p=\sum_w s_w|V(w)|^p$ and operator $PV(w)=\sum_i\pi_i V(wi)$. In this section $p\ge2^{640}$. By Hölder’s inequality, since $s_{wi}=\lambda s_w$,

$$
\left\lVert PV\right\rVert_{p,s}\le B_p\left\lVert V\right\rVert_{p,s},\qquad
 B_p=\left(\sum_i\pi_i^{p/(p-1)}\lambda^{-1/(p-1)}\right)^{(p-1)/p}.
$$

To see this directly, apply Hölder to each row with factors $\pi_i\lambda^{-1/p}$ and $\lambda^{1/p}V(wi)$; multiply the resulting $p$th-power inequality by $s_w$ and sum, observing that the children each occur once and that roots are omitted from this last sum.

Substitution of the weights yields

$$
\log B_p=-\frac{\log Z}p+
 \frac{p-1}p\log\sum_i\pi_i e^{-L_i/(p-1)}.
$$

Using $e^{-t}\le1-t+t^2/2$ for $t\ge0$, $\log(1+t)\le t$ for $t>-1$, and $L_i<180$, gives

$$
\log B_p\le-\frac{\overline L+\log Z}p+
 \frac{16200}{p(p-1)}.
$$

The disjointness inside $P$ implies $|I|\lambda^3\le1$ by volume. Since $L_i\ge l$, we have $Z\le |I|\lambda^2\le1/\lambda$, and so $A_0=\overline L+\log Z<360$. Also $A_0>l>1$. Let $x_0=(A_0-16200/(p-1))/p>0$. Then $1-B_p\ge1-e^{-x_0}\ge x_0-x_0^2/2$. Consequently

$$
p(1-B_p)\ge A_0-\frac{32400+64800}{p}> A_0-\frac{2^{22}}p,
$$

which proves

$$
1-B_p\ge \frac{\overline L+\log Z-2^{22}/p}{p}>0 .\tag{8}
$$

## Passing from the tree to the weighted integral

Fix $u\in C_c^1(\Omega)$, extend it by zero to $\mathbb R^3$, and set $g=d|\nabla u|$. The extension is $C^1$ since the compact support has positive distance from $K$. Write $\left\lVert \cdot\right\rVert_p$ for the $L^p(\mu)$ norm. Let $\alpha=2^{-32}$ and define the rescaled-ball average

$$
v(x)=\frac{\int_{B(x,\alpha d(x))}u(y)\,\mathrm dy}{\mathrm{vol}(B(x,\alpha d(x)))}
     =\frac{\int_{B(0,1)}u(x+\alpha d(x)\xi)\,\mathrm d\xi}{\mathrm{vol}(B(0,1))},
 \qquad V(w)=v(z_w).
$$

All these balls lie in $\Omega$. If $v(x)\ne0$, its ball meets the support of $u$. Thus $d(x)$ is bounded above and below by positive constants, since $d(y)$ is bounded above and below on the support and $(1-\alpha)d(x)\le d(y)\le(1+\alpha)d(x)$ in the ball. Also $x$ is bounded, so $v$ is compactly supported in $\Omega$. The average is continuous by its fixed-unit-ball expression. The anchor bounds force only finitely many nonzero entries $V(w)$: their scales are bounded below and above, and in each generation only finitely many periodic copies intersect a bounded region.

### The transport estimate for a moving mean

The variable-radius averaging technique is not new: [Yessirkegenov, Section 7, proof of Lemma 7.1](https://arxiv.org/html/2612.37951v1) uses the radius $d(x)/2$ and the deformations $x+t(d(x)/2)z$ in a weighted endpoint argument. That work credits the variable-radius smoothing and rank-one Jacobian estimates of [Chu, Miller, Walkington and Wang, Section 3, Lemma 3.2 and Corollaries 3.3–3.4](https://arxiv.org/html/2004.09589). Here the averaging is instead combined with quasihyperbolic path transport and an effective branching gain for the $s=2$ Hardy quotient at large $p$.

Put

$$
A_\alpha=\frac{1+\alpha}{1-\alpha},\qquad
 C_\alpha=\frac{(1+\alpha)^2}{\alpha^3\mathrm{vol}(B(0,1))}
 \le4\alpha^{-3}.
$$

Here the unit ball contains the cube of side one centered at zero. In particular $\log C_\alpha<68$. Along any Lipschitz path $\rho$ in $\Omega$, the scalar $d\circ\rho$ is Lipschitz. Differentiate the rescaled-ball expression almost everywhere: the derivative inside the average has absolute value at most $(1+\alpha)|\rho'|\,|\nabla u(\rho+\alpha d(\rho)\xi)|$. This differentiation is justified by dominated convergence at points of differentiability of $\rho$ and $d\circ\rho$, since $u$ is $C^1$ with bounded derivative; the average along the path is absolutely continuous by the same uniform Lipschitz bound. Since $d(y)\ge(1-\alpha)d(x)$ in the moving ball, Jensen’s inequality, affine change of variable, and $d(y)\le(1+\alpha)d(x)$ give

$$
|(v\circ\rho)'|
 \le A_\alpha\frac{|\rho'|}{d(\rho)}
 \left(\frac{C_\alpha}{d(\rho)}
 \int_{B(\rho,\alpha d(\rho))} g^p\,\mathrm d\mu\right)^{1/p}.
$$

The straight segment from $\rho$ to any point of its averaging ball has quasihyperbolic length at most $\alpha/(1-\alpha)<1$. If a path starts at anchor $z_w$ and has length at most $M$ in the quasihyperbolic metric, each point on it has $d(\rho)\ge s_w e^{-M}$ by (5), and all these averaging balls lie in $B_k(z_w,M+1)$. Integrating the preceding bound therefore gives

$$
|v(\rho_{\mathrm{end}})-V(w)|
 \le A_\alpha M
 \left(\frac{C_\alpha e^M}{s_w}
 \int_{B_k(z_w,M+1)} g^p\,\mathrm d\mu\right)^{1/p}.\tag{9}
$$

The geometric paths already constructed are piecewise linear; one may parametrize them by Euclidean arclength. The same bound holds for any compact rectifiable path in the open set.

For a child path the actual length is at most $L_i<180$. Bounding the factors inside the root by $M=180$ but retaining $L_i$ outside the root, we obtain

$$
|V(wi)-V(w)|\le A_\alpha L_i
 \left(\frac{C_\alpha e^{180}}{s_w}
 \int_{B_k(z_w,181)}g^p\,\mathrm d\mu\right)^{1/p}.
$$

Average this inequality with $\pi_i$, take the sequence norm, and apply (7) at $181$. As $\log C_\alpha+180+20\cdot181<40D$, we have

$$
\left\lVert V-PV\right\rVert_{p,s}\le e^{40D/p}A_\alpha\overline L\left\lVert g\right\rVert_p.
$$

The triangle inequality and contraction give

$$
(1-B_p)\left\lVert V\right\rVert_{p,s}\le e^{40D/p}A_\alpha\overline L\left\lVert g\right\rVert_p .\tag{10}
$$

### Measurable covering cells

Enumerate the anchors, and assign each point of $\Omega$ to the first anchor ball of radius $D+1$ containing it. These balls cover $\Omega$ by the net bound, and are Euclidean open: at any point a sufficiently small Euclidean segment has small quasihyperbolic length because the clearance is positive. The resulting disjoint cells $E_w$ are measurable. Let $V_*(x)=V(w)$ on $E_w$. By (6),

$$
\left\lVert V_*\right\rVert_p^p\le\sum_w e^{6(D+1)}s_w|V(w)|^p,
 \qquad \left\lVert V_*\right\rVert_p\le e^{40D/p}\left\lVert V\right\rVert_{p,s}.
$$

For each $x\in E_w$, there exists a path from $z_w$ of cost less than $D+1$ (by the definition as an infimum). Using (9) with $M=D+1$ and allowing radius $D+3$ for the averaging balls gives

$$
|v(x)-V_*(x)|\le A_\alpha(D+1)
 \left(\frac{C_\alpha e^{D+1}}{s_w}
 \int_{B_k(z_w,D+3)}g^p\,\mathrm d\mu\right)^{1/p}.
$$

Integrate on $E_w$, apply (6), sum over cells and apply (7). Since

$$
\log C_\alpha+(D+1)+6(D+1)+20(D+3)<40D,
 \qquad A_\alpha(D+1)<2D,
$$

we conclude

$$
\left\lVert v-V_*\right\rVert_p\le2De^{40D/p}\left\lVert g\right\rVert_p .\tag{11}
$$

### Smoothing error without a Morrey estimate

For $t\in[0,1]$ and $\xi\in B(0,1)$ put $T_{t,\xi}(x)=x+t\alpha d(x)\xi$. This map sends $\Omega$ to itself, is Lipschitz, and satisfies

$$
|T_{t,\xi}(x)-T_{t,\xi}(y)|\ge(1-\alpha)|x-y|,
 \qquad (1-\alpha)d(x)\le d(T_{t,\xi}(x))\le(1+\alpha)d(x).
$$

The first bound follows from the 1-Lipschitz property of $d$. Thus the inverse on its image is $(1-\alpha)^{-1}$-Lipschitz. Lebesgue measure of preimages is at most $(1-\alpha)^{-3}$ times Lebesgue measure, by the Lipschitz image bound for three-dimensional Hausdorff measure (a fixed multiple of Lebesgue measure). This bound does not require surjectivity. Combining it with the distance bounds yields, for any nonnegative measurable $f$,

$$
\int_\Omega f(T_{t,\xi}(x))\,\mathrm d\mu(x)
 \le \frac{(1+\alpha)^2}{(1-\alpha)^3}
 \int_\Omega f(y)\,\mathrm d\mu(y).
$$

For completeness, apply the measure bound first to $f(y)d(y)^{-2}$ after using $d(x)^{-2}\le(1+\alpha)^2d(T_{t,\xi}(x))^{-2}$; the integration inequality follows from approximation by nonnegative simple functions. The measure bound holds for Borel sets and extends as needed by completion, or one may apply it only to the continuous function $g^p$ here.

The ordinary fundamental theorem along the straight segment gives

$$
|u(x)-u(T_{1,\xi}(x))|
 \le \frac{\alpha}{1-\alpha}\int_0^1g(T_{t,\xi}(x))\,\mathrm dt .
$$

Average over $\xi$ in the unit ball and use Jensen twice (the two averaging measures are probabilities), then Tonelli and the integral distortion inequality with $f=g^p$. It follows that

$$
\left\lVert u-v\right\rVert_p\le\frac{\alpha}{1-\alpha}
 \left(\frac{(1+\alpha)^2}{(1-\alpha)^3}\right)^{1/p}\left\lVert g\right\rVert_p
 <\left\lVert g\right\rVert_p .
$$

Indeed, $0<\alpha=2^{-32}<1/16$, and for $p\ge1$ the prefactor is at most $(1/15)(17/16)^2(16/15)^3<1$. Combining this estimate with (11) and the cell norm bound proves

$$
\left\lVert u\right\rVert_p\le e^{40D/p}\left(\left\lVert V\right\rVert_{p,s}+3D\left\lVert g\right\rVert_p\right).\tag{12}
$$

## Conclusion and scope

For a nonzero test function $u$ the denominator $\left\lVert g\right\rVert_p$ is positive: if $g=0$ almost everywhere, continuity implies $\nabla u=0$ throughout the connected domain, and compact support forces the resulting constant to be zero. Combining (8), (10), and (12), we obtain

$$
\frac{\left\lVert u\right\rVert_p}{p\left\lVert g\right\rVert_p}\le
 e^{80D/p}A_\alpha
 \frac{\overline L}{\overline L+\log Z-2^{22}/p}
 +\frac{3De^{40D/p}}p.
$$

All constants are now explicit. From (4), $\log Z>2^{-14}$, using $\log(1+t)\ge t/(1+t)$. Hence $\delta=\log Z-2^{22}/p>2^{-15}$. Since $\overline L<180$,

$$
\frac{\overline L}{\overline L+\delta}
 \le\frac{180}{180+2^{-15}}<1-2^{-23}.
$$

Also $A_\alpha<1+2^{-30}$ and $D/p\le2^{-60}$. For $0\le t\le1$, $e^t\le1+2t$, by convexity and $e<3$. Thus $e^{80D/p}<1+2^{-52}$ and $e^{40D/p}<2$. The first term above is less than $1-2^{-23}+2^{-29}$ while the second is less than $2^{-57}$. Their sum is less than $1-2^{-24}$. Therefore

$$
\frac{\left\lVert g\right\rVert_p}{\left\lVert u\right\rVert_p}>\frac1{p(1-2^{-24})}.
$$

Because $\left\lVert g\right\rVert_p^p=\int d^{p-2}|\nabla u|^p\,\mathrm dx$ and $\left\lVert u\right\rVert_p^p=\int d^{-2}|u|^p\,\mathrm dx$, taking the infimum over the actual $C_c^1(\Omega)$ test class proves Theorem 2. The weak inequality in the theorem is the one justified by the infimum; strict comparison with $1/p$ remains.

Together with Theorem 1, this establishes the asserted answer to Problem 8. The counterexample gives neither an optimal threshold nor a classification of the sharp constant in dimension three. The written mathematical argument is independently audited. In the pinned Lean 4.36.0 environment, `HardySourceCrosswalk.avkhadiev_source_form` proves the universal upper bound of Theorem 1 for every nonempty proper open set, every dimension $n\ge4$, and every real $p\ge1$. The theorem `HardyActualEffectiveCounterexample.effective_counterexample` proves the existence of a single nonempty proper open and path-connected domain with the stated power inequality and strict comparison for every real $p\ge2^{640}$. It uses the literal source constant, with the distance to the frontier and the Euclidean gradient of compactly supported $C^1$ tests. Both principal source theorems compile with only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`; there are no additional geometric or analytic certificate premises. The classical sharpness argument above is given as a written proof. A provisional search of the literature and mathematical-result repositories found no equivalent prior refutation; absence of an antecedent is not an absolute-priority claim.

## References

1. F. G. Avkhadiev, *Hardy–Rellich Type Inequalities with Sharp Constants*, Kazan Federal University, 2026, Chapter 7, equation (7.13), Problem 8, p. 308. [Original statement](https://shelly.kpfu.ru/e-ksu/docs/F_527803482/K_2_Avkhasiev.pdf#page=308).
2. F. G. Avkhadiev, Selected results and open problems on Hardy–Rellich and Poincaré–Friedrichs inequalities, *Analysis and Mathematical Physics* **11** (2021), 134. [DOI](https://doi.org/10.1007/s13324-021-00568-3).
3. N. Yessirkegenov, Sharp Hardy constants on arbitrary domains and Davies' conjecture, [arXiv:2612.37951v1](https://arxiv.org/abs/2612.37951v1), 22 December 2026, Corollary 6.6, Remark 6.7 and Section 7, proof of Lemma 7.1.
4. T. Chu, G. L. Miller, N. J. Walkington and A. L. Wang, Weighted Cheeger and Buser inequalities, with applications to clustering and cutting probability densities, [arXiv:2004.09589v3](https://arxiv.org/abs/2004.09589v3), 6 May 2020, Section 3, Lemma 3.2 and Corollaries 3.3–3.4.
5. Related background (not used as a premise): P. Koskela and J. Lehrbäck, Weighted pointwise Hardy inequalities, *J. London Math. Soc.* **79** (2009), 757–779. [DOI](https://doi.org/10.1112/jlms/jdp013).
