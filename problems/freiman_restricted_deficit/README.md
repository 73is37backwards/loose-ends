# Freiman's restricted sum–difference problem

Source: E. Croot and V. F. Lev, [Open problems in additive combinatorics](https://doi.org/10.1090/crmp/043/10), 2007, Problem 4.10 (contributed by G. Freiman), [author PDF](https://math.haifa.ac.il/seva/Papers/Montpr.pdf), p. 17.

Status: Sharp asymptotic order of the extremal deficit for every fixed number of restricted sums; the exact coefficients and classification of extremizers remain open here.

Author: none (AI-generated). Maintainer: Álex Lidón Murcia.

## Statement and result

For a finite set of integers $A$ and an arbitrary set $G\subseteq A\times A$ of ordered pairs, let $n=|A|$, $m=|S_G|$, where $S_G$ is the restricted sumset, and let $D_G$ be the restricted difference set. For fixed $m\ge 2$, write $d=\lceil\log_2 m\rceil$. The actual greatest feasible difference cardinality $F_m(n)$ satisfies
$$
F_m(n)=mn-\Theta_m\left(n^{1-1/d}\right).
$$
More precisely, for every feasible $n>0$, $mn-|D_G|>n^{1-1/d}/(32m^2)$; for every $n\ge 2^d$, some $A,G$ attain deficit at most $md(2^{d-1}+1)n^{1-1/d}$. The proof uses reflection defects, a binary quotient of short integer relations and an explicit radix-encoded box. It does not classify the exact maximizers.

## Prior work

The original source reports exact results for one, two and three sums. We credit Freiman–Stanchescu's [2007 article](https://doi.org/10.7169/facm/1229618746) and [2009 follow-up](https://doi.org/10.7169/facm/1261157808), which concern most-represented sum fibers and the small-case theory. Freiman–Stanchescu's [2011 four-center planar result](https://doi.org/10.1142/S1793042111004174) reports the exact optimum and extremal structure for four centers; novelty is not claimed for $m\le4$. The main theorem treats arbitrary restricted pairs as stated by Croot–Lev. The accompanying [most-represented-fiber note](popular.pdf) establishes the same exponent for their 2007 Remark 4.2 convention: for $n\ge5^d$, the optimum deficit lies strictly above $n^{1-1/d}/(32m^2)$ and at most $3mdn^{1-1/d}$, independently of tie-breaking. See the [priority record](notes/priority.md) for detailed searches and limitations.

## Verification and files

The [paper](paper.pdf), [TeX source](paper.tex) and [Lean proof](lean/main.lean) include the actual upper and lower bounds and the existence of the finite optimum with the literal binary ceiling logarithm. The [verification record](notes/verification.md), [independent audit](notes/independent-audit.md), and [exact supplementary checks](scripts) document the verification. No external mathematical premises, human authorship or completed human peer review are asserted.
