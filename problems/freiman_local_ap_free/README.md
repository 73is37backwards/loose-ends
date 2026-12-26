# Freiman: local progression-free density

**Source:** [Croot–Lev (2007), §3.5, p. 12 of the author version](https://ecroot.math.gatech.edu/E2S-01-11.pdf).  
**Status:** Exact finite characterization for every local window length; exact values for lengths 3–8.

## Statement and result

Among increasing sequences of nonnegative integers in which every $s$ consecutive terms contain no three-term arithmetic progression, maximize upper density. For every integer $s\ge3$, the maximum is rational and attained by a periodic sequence. Its reciprocal is the minimum mean weight of a cycle in an explicitly specified finite graph. The maximum is $2/3$ for $s=3,4$, and $4/9$ for $5\le s\le8$. The formula is algorithmic; a simple closed form or asymptotic in $s$ is not asserted.

## Prior work

The survey gives general factor-two estimates and examples of density $2/3$ at $s=4$ and $4/9$ at $s=8$. The result here proves periodic optimality, rationality, a finite characterization and matching bounds for the stated lengths. Searches found no equivalent earlier characterization; this is not a guarantee of priority.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/freiman_local_ap_free/paper.pdf) · [Lean](lean/) · [Verification](verification.md) · [Exact checks](scripts/check.py)
