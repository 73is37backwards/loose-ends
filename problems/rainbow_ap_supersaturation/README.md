# Rainbow arithmetic progressions in balanced colourings

**Source:** [Jungić–Licht–Mahdian–Nešetřil–Radoičić (2003), Conjecture 5.6](https://doi.org/10.1017/S096354830300587X); repeated in [Jungić–Nešetřil–Radoičić (2005), Conjecture 4](https://math.colgate.edu/~integers/a9int2003/a9int2003.pdf).  
**Status:** Proved.

## Statement and result

Colour the integers from 1 to 3n with three colours, exactly n of each. The conjecture asserts that the minimum number of three-term arithmetic progressions whose three terms have different colours grows at least linearly in n.

For every n ≥ 2^400, there are at least n distinct rainbow progressions. The proof in fact gives a lower bound of 2^(-21) n^(11/10). It finds many balanced residue classes and applies the known finite rainbow existence theorem.

## Prior work

[Axenovich–Fon-Der-Flaass (2004), Theorem 3](https://doi.org/10.37236/1754) proves that a rainbow progression exists when every colour class has size strictly larger than (m+4)/6 in an interval of length m. The present argument amplifies that existence theorem to a multiplicity bound. A literature screen located no earlier proof of the balanced multiplicity conjecture; priority is not guaranteed.

## Verification and files

[Paper](paper.pdf) · [Lean](lean/) · [Verification](verification.md)
