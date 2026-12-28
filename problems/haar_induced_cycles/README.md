# Induced cycles in cubic abelian Haar graphs

**Source:** [Henning–Joos–Löwenstein–Sasse, Conjecture 1](https://arxiv.org/abs/1406.0606).  
**Status:** Partial result; written proof and reproducible checks, with the arithmetic in Lean.

## Statement and result

Every connected cubic Haar graph over a finite abelian group has an induced collection of disjoint chordless cycles covering at least half the vertices. This also holds for connected cubic Cayley graphs of generalized dihedral groups. The general cubic-graph conjecture remains open within the scope of this work.

## Prior work

The archived paper distinguishes the [Davis short-factor cases](https://itsdavis.com/solved-conjectures/results/induced-cycles-short-factors/) and previously classified families from the full Haar case. No external bound is used in the proofs.

## Verification and files

Run `python3 scripts/check_haar_constructions.py` and `python3 scripts/check_haar_quotients.py` from this folder. These finite checks cover 4,644 small lattice normal forms and 5,297 middle-range period triples; Lean does not formalize the construction itself.

Lean checks only the finite arithmetic. [One script](scripts/check_haar_constructions.py) rebuilds the selected vertices from Lean's certificates and checks their degrees; [another](scripts/check_haar_quotients.py) finds certificates independently, so its counts by type differ.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/haar_induced_cycles/paper.pdf) · [Lean](lean/) · [Checks](scripts/)
