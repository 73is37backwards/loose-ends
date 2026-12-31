# Sharp near-critical reverse Littlewood–Offord bounds

**Source:** [Hollom–Portier–Souza (2025)](https://arxiv.org/abs/2503.24202), §7, equation (7.1) and the question following it; [JLMS (2026)](https://doi.org/10.1112/jlms.70539).\
**Status:** Proved; the sharp order of the near-critical coefficient, not its leading constant.

## Statement and result

For indexed planar unit vectors $v_1,\ldots,v_n$, let $F_{2,r}(n)$ be the infimum, over all such families, of the probability that their signed sum lies in the closed disk of radius $r$, with independent uniform signs. Define $c_\delta$ as the limit inferior of $n F_{2,1+\delta}(n)$ along odd $n$. The authors asked how it behaves as $\delta$ tends to zero from above.

For $0<\delta\le1/4$, we prove

$$10^{-12}\sqrt\delta\le c_\delta\le13000\sqrt\delta.$$

The lower bound holds for every odd $n$; the matching upper bound holds for every odd $n\ge17$ with $n\delta\ge5$. Thus the order is $\sqrt\delta$. The exact leading coefficient remains open.

## Prior work

The source proved a lower bound of order $\delta^2\exp(-O(\delta^{-2}))$. [Li](https://hexagonmath.org/2612.00796v1) determined the exact radius-one probability; we use his minimum-arc pairing and counting argument, combined with a new anisotropic collision estimate. The upper bound uses the source's three-direction configuration (§5) at the different tilt scale $1/\sqrt k$. [Kostomlatsky](https://doi.org/10.83249/18yj-v049), 23 December 2026, explicitly excludes radii just above one. No equivalent near-critical result was found.

## Verification and files

[Lean](lean/main.lean) checks both finite bounds and the liminf statement. The lower bound explicitly uses the geometric and abstract counting consequences of Li's Lemmas 3.1–3.3 and Proposition 4.2 as prior premises; hereditary deletion, new rectangle estimate and collision law are formalized. The upper bound is unconditional. No extra axioms are added.
