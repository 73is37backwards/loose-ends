# Coupled quadruple links and safe pins for Erdős #835

Scope. These conditions follow from a hypothetical original solution at
$k=16$ with an order-17 point symmetry. They do not follow from the
existence of an isolated cyclic SQS(20) and do not exhibit one.

Use the 17-point moving set $O=\mathbb Z_{17}$ and the set $F$ of 15 fixed
points. Normalize one base colour so its block through $F$ is
$F\cup\lbrace 0\rbrace$. For each $i\in F$ let $M_i$ be the starter of pairs in
blocks with fixed part $F\setminus\lbrace i\rbrace$. These starters partition the
edges on $O\setminus\lbrace 0\rbrace$. Let $T_{ij}$ be the finite triple systems
from Proposition 13.1 of [the research notes](https://github.com/73is37backwards/loose-ends/blob/1202451693c310c3236b1b22b3e73e2a32ed0048/problems/erdos_0835/research_notes.md#13-symmetries-of-order-k1-and-starters).
For $t\in\binom{O}{3}$, put

$$
  E_t=\lbrace \lbrace i,j\rbrace :t\in T_{ij}\rbrace .
$$

It is a perfect matching of the fixed indices $i$ for which $t$
contains no edge of $M_i$: the $T_{ij}$ for fixed $i$ partition
exactly those triples. Its size is 7 when $0\in t$, and 6 otherwise.
The reason is that $t$ then has respectively one or three nonzero
edges, and any two such edges belong to different starters because they
share a point.

Fix a finite quadruple $B$. For each fixed triple $J$, the derived
SQS(20) link on $O\cup J$ includes $B$ exactly when the original
base has block $B\cup(F\setminus J)$. Denote the collection of such
triples $J$ by $\mathcal A_B$. Then $\mathcal A_B$ is a triangle
decomposition of

$$
   K_{15}\setminus \bigcup_{t\in\binom B3} E_t.
$$

To prove this fix $P=\lbrace i,j\rbrace\subset F$. The 15-set $`(O\setminus B)\cup P`$ extends to a unique base block. An extension by $x\in B$
has as its complement the block with finite triple $`B\setminus \lbrace x\rbrace`$ and fixed part $F\setminus P$. An extension by $`u\in F\setminus P`$ has as its complement the block with finite quadruple $B$ and
fixed part $F\setminus(P\cup\lbrace u\rbrace)$. Base colours are complement-closed,
so exactly one of these alternatives occurs. Thus each retained edge
$P$ occurs in exactly one triangle, and the four removed matchings
are disjoint. Moreover, for every orbit of finite quadruples, the 17
sets $\mathcal A_{B+a}$, $a\in O$, partition all 455 fixed triples:
each $O\cup J$ uses exactly one representative of that orbit.

If $0\in B$, the removed matchings have total size $3\cdot7+6=27$,
so $|\mathcal A_B|=(105-27)/3=26$. Otherwise they have total size 24,
and $|\mathcal A_B|=27$. In fact, for each fixed point $i$,

$$
 \bigl|\lbrace J\in\mathcal A_B:i\in J\rbrace \bigr|=5+\bigl|M_i\cap \tbinom B2\bigr|.
$$

Indeed, $i$ is absent from exactly two of the four removed matchings
per starter edge of $B$: each internal edge lies in two faces,
and no face can contain two disjoint edges. Thus its degree in the
triangle-decomposed graph is $14-4+2|M_i\cap\binom B2|$. This degree
is twice the claimed count.

## Pinning without losing any original cyclic solution

As a consequence one may demand an arbitrary finite quadruple $B$
and an arbitrary nonzero pair $e$ in the same designated link, where
the latter is imposed as the block through the two extra points
opposite its starter index. The starter containing $e$ is unique,
and at least five links in $\mathcal A_B$ contain its index. Relabel
the retained fixed triple to the three conventional extra names.

A stronger specific reduction uses

$$
  B=\lbrace 1,4,13,16\rbrace ,\quad e=\lbrace 1,16\rbrace ,\quad
  e_1=\lbrace 1,4\rbrace ,\quad e_2=\lbrace 13,16\rbrace ,\quad e_3=\lbrace 1,13\rbrace .
$$

The three alternative edges are in distinct starters: $e_1,e_2$
have the same unsigned difference, and $e_3$ meets both. Each meets
$e$, so they also avoid the starter $i$ containing $e$. Because
$e\subset B$, the degree of $i$ in the triangle-decomposed graph
is at least 12; at most two other fixed indices are missing. At
least one of the three alternative starters has its index $j$
adjacent to $i$ there. The edge $\lbrace i,j\rbrace$ is then in one triangle
of $\mathcal A_B$. That link contains $B$ and includes both
the double-extra block for $e$ and the double-extra block for the
corresponding $e_a$, with different pairs of extras. Finally,
negation fixes $B,e,0$ and swaps $e_1$ and $e_2$, so only
the two cases $e_1$ and $e_3$ need be checked. These are canonical
choices for testing the original problem, not an assertion that
any isolated link satisfies them.

Concretely, on $O\cup\lbrace 17,18,19\rbrace$, require the four blocks
$\lbrace 0,17,18,19\rbrace$, $B$, $e\cup\lbrace 18,19\rbrace$, $e_a\cup\lbrace 17,19\rbrace$.
If both complete pinned exact cover instances are UNSAT, the
original order-17 case is impossible. A SAT witness in either is
a real cyclic SQS(20) with those pins, but need not lift. A cutoff
does not rule anything out. Do not combine these pins with the
previous rank-19 pin unless the joint choice is justified separately.
