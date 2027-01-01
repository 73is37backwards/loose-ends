# Rainbow arithmetic progressions in balanced colourings

**Source:** [Jungić–Licht–Mahdian–Nešetřil–Radoičić (2003), Conjecture 5.6](https://doi.org/10.1017/S096354830300587X); repeated in [Jungić–Nešetřil–Radoičić (2005), Conjecture 4](https://math.colgate.edu/~integers/a9int2003/a9int2003.pdf).\
**Status:** Proved, with the optimal order of growth.

## Statement and result

Colour the integers from 1 to 3n with three colours, exactly n of each. The conjecture asserts that the minimum number of three-term arithmetic progressions whose three terms have different colours grows at least linearly in n.

The elementary proof gives at least n distinct rainbow progressions for n ≥ 2^400. The archived refinement 2^(-21) n^(11/10) is not separately formalized. The weighted large sieve proof strengthens this to Θ(n²), determining the exact order of growth. It supplies explicit constants, not the limiting optimal coefficient.

## Prior work

[Jungić and Radoičić (2003)](https://math.colgate.edu/~integers/d18/d18.pdf) proved that an equinumerous three-coloring has at least one rainbow progression, without a growing lower bound on their number. [Axenovich–Fon-Der-Flaass (2004), Theorem 3](https://doi.org/10.37236/1754) proves that a rainbow progression exists when every colour class has size strictly larger than (m+4)/6 in an interval of length m. The present arguments amplify that existence theorem to multiplicity bounds, using elementary averaging and the [weighted Farey-fraction inequality of Montgomery–Vaughan (1973), equation (2.6)](https://doi.org/10.1112/S0025579300004708), respectively. A literature screen located no earlier proof of the balanced multiplicity conjecture; priority is not guaranteed.

## Verification and files

The linear bound is fully proved in Lean, including the finite rainbow theorem of Axenovich–Fon-Der-Flaass. The quadratic deduction assumes only the published weighted Farey-fraction inequality of Montgomery–Vaughan. The Fourier conversion and reduced-fraction grouping are formalised, not assumed.

[Elementary paper (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/rainbow_ap_supersaturation/paper.pdf) · [Quadratic paper (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/rainbow_ap_supersaturation/quadratic.pdf) · [Lean](lean/) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/rainbow_ap_supersaturation/verification.md)
