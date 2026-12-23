# Erdős #727

**Source:** [Erdős Problems #727](https://www.erdosproblems.com/727).  
**Status:** Partial result; the cases $k=2,3$ are checked in Lean.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

Are there infinitely many $n$ such that $((n+k)!)^2$ divides $(2n)!$ for fixed $k\ge2$? Yes for $k=2$ and $k=3$. The $k\ge4$ cases are not settled here.

## Prior work

The $k=2$ proof formalizes [the candidate argument by Rexyysilent](https://github.com/Rexyysilent/erdos-727-k2-candidate). The $k=3$ proof extends its method to a different quadratic family.

## Verification and files

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [Checks](scripts/) · [Technical notes and computed counts](NOTES.md)
