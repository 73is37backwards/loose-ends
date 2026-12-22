# Erdős #835: Prior and independent work

[Problem overview](../README.md) · [Notes index](README.md)

## Prior and independent work

- S. F. Jørgensen, arXiv:2502.15019 (20 February 2025), Proposition 4.5 and Example 4.6: k+1 composite and k = 10, 12, phrased as $\alpha(J(2k,k))<C_k$ (where $C_k=\binom{2k}{k}/(k+1)$ is the Catalan number). This is the earliest source we know for these cases.
- J. Ma and Q. Tang, [note on Problem 835](https://github.com/QuanyuTang/erdos-problem-835/blob/main/On_Problem_835.pdf) (forum, 31 December 2025): k+1 composite, by the divisibility conditions of derived designs and Lucas' theorem.
- [literature_and_barriers.md](literature_and_barriers.md) (9 December 2026) summarizes the sources and the forum thread, and records three barriers: every derived structure is a large set LS(t, t+1, k+1+t) whose divisibility conditions all hold when k+1 is prime; by Keevash's theorem an argument at a bounded level t can exclude only finitely many prime k+1; and integer-valued large sets exist, so no linear certificate modulo any m applies without symmetry.

See the [problem page](https://www.erdosproblems.com/835), [forum](https://www.erdosproblems.com/forum/thread/835) and [literature summary](https://erdosproblems.ai/wiki/problems/set_systems/E0835). The latter records earlier exclusions of k = 10,12 in December 2025 and the derived-design argument in May 2026, as well as earlier complement-symmetry arguments. Direct verification of these forum dates remains pending; see the audit in the research notes. The original paper is unchanged.


The 12 December search included the [formal statement and history](https://github.com/google-deepmind/formal-conjectures/commits/main/FormalConjectures/ErdosProblems/835.lean), [issue 967](https://github.com/google-deepmind/formal-conjectures/issues/967), the [related MathOverflow question](https://mathoverflow.net/questions/490035/exact-team-splitting), and indexed searches of arXiv, GitHub, Palomar, Zenodo and Preprints.org. The accessible results did not identify this group bound. Indexes and cached histories may be incomplete. No priority claim is made. The matching identity, fixed-point descent argument and prime-order tables were already in this repository at `1202451`.

### Additional search for repair and distance

The 12 December follow-up covered maximal partial Steiner systems, signed designs, Johnson graph extensions, sparse marginals, and near-optimal constant-weight codes. The [integral design theorem](https://arxiv.org/abs/1401.3665) of Graver–Jurkat and Wilson supplies existence with unrestricted integer coefficients. The new argument needs a small correction. The [spectrum for triples](https://doi.org/10.1007/BF01388482) was determined by Colbourn, Rosa and Znám in 1993. The [trade volume results](https://arxiv.org/abs/1810.02296) of Ghorbani, Kamali, Khosrovshahi and Krotov (2020) are used explicitly at k = 16. The matching identity and the cyclic bounds already appear in the repository at `1c5e488`. The [large set theorem](https://arxiv.org/abs/1802.05900) for fixed block size gives examples for the general-order repair result. It does not give the needed large sets on $2k$ points. No equivalent exponential repair theorem was located in the accessible searches. Priority and independent review remain open.
