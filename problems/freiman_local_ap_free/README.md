# Freiman: local progression-free density

**Source:** [Croot–Lev (2007), §3.5, p. 12 of the author version](https://ecroot.math.gatech.edu/E2S-01-11.pdf).  
**Status:** Already known; proved again here and checked in Lean. Exact finite characterization for every local window length; exact values for lengths 3–8.

## Statement and result

Among increasing sequences of nonnegative integers in which every $s$ consecutive terms contain no three-term arithmetic progression, maximize upper density. For every integer $s\ge3$, the maximum is rational and attained by a periodic sequence. Its reciprocal is the minimum mean weight of a cycle in an explicitly specified finite graph. The maximum is $2/3$ for $s=3,4$, and $4/9$ for $5\le s\le8$. The formula is algorithmic; a simple closed form or asymptotic in $s$ is not asserted.

## Prior work

The survey gives general factor-two estimates and examples of density $2/3$ at $s=4$ and $4/9$ at $s=8$. [Ferudun (29 September 2026)](https://eulersolve.org/papers/aim-combinatorics-0209/) proved the finite characterization, with rationality, a periodic optimum and the values $2/3$ for $s=3,4$ and $4/9$ for $5\le s\le8$. He also described all the optimal sequences. This repository supplies its own Lean verification, not a new extremal theorem.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/freiman_local_ap_free/paper.pdf) · [Lean](lean/) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/freiman_local_ap_free/verification.md) · [Exact checks](scripts/check.py)
