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

### Subsequent modular-obstruction paper (21 December 2026)

Ethan Cheung Wang, [*Erdős #835: Lucas–Modular Automorphism Obstruction and Universal Structural Theorems in Lean 4*](https://isitsolved.com/journal/2612.01729/erdos-835-lucas-modular-automorphism-obstruction-and) (iis:2612.01729, 21 December 2026), studies prime-order symmetry exclusions and a separate Lean implementation. Its Theorems 2.1–3.2 concern incidence, complementation, derivation and fixed-point restriction, overlapping the results already recorded here; it does not resolve the coloring question.

For a precise comparison, Theorem 4.1 of that paper is the inequality in part (3) of [Theorem 6.1 of these notes](research_notes.md), already present on [6 December 2026](https://github.com/73is37backwards/loose-ends/tree/330b9eb1bde5ae6ba022679b47060bcea6e3801c/problems/erdos_0835) and formalized in `prime_order.lean` and `types.lean`. Part (3) also gives the congruence

$$I(T)\equiv f\lambda_s\pmod q,\qquad I(T)\ge f(\lambda_s\bmod q).$$

Thus whenever $I(T)<q$, the nonnegative integer $I(T)-f(\lambda_s\bmod q)$ is divisible by $q$ and smaller than $q$, so is zero. In the setup of Wang's Theorem 4.2 (using its notation), $f=r_0+1$ and $I(T)=\binom{m+t}{t}<q$. The proposed divisibility law follows directly: $r_0+1$ divides $\binom{m+t}{t}$. The three example exclusions in Theorems 4.3–4.5 therefore already follow from the earlier condition (C3). The later presentation explicitly isolates this arithmetic corollary; its reported numerical comparison is with the slice reduction, not with the full earlier condition. The later [census source](https://github.com/Ethan-prog-netizen/erdos-835-287-progress/blob/e85c85bb0b028beef2fc51e3d43ea3c9468c4ccd/verify_835_lucas_modular.py) actually tests both clauses of (C3). Its counts were reproduced separately, and [the comparison script](../scripts/check_lucas_comparison.py) confirms that all 1,135 modular exclusions among the 1,368 types inspected (including all 85 beyond the slice reduction) are excluded by the earlier `admissible` function. This comparison concerns the scope of the statements and their recorded dates, not a claim about anyone's independent derivation or absolute historical priority.
