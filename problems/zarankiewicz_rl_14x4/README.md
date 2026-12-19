# The recursive-line Zarankiewicz number on a 14-by-4 grid

**Source:** Zhiwei Chen and Yannan Chen, [Recursive-Line Zarankiewicz Numbers with Four Columns](https://arxiv.org/html/2609.11093v2#S5.SS1), Problem 5.1 (September 2026).

**Status:** ✅ Exact value by an analytic upper bound and a checked construction. Both bounds are verified in Lean 4. Not peer reviewed.

An admissible configuration consists of disjoint singleton cells and disjoint pairs of cells. Its singletons form a largest rectangle-free set, and the selected edges satisfy the strengthened recursive rectangle criterion `RW3+` of [Löfberg and Qi](https://arxiv.org/html/2608.30555v3). The number $z_{\mathrm{RL}}(m,n)$ is the maximum total number of selected edges on an $m$-by-$n$ grid.

**Result:** $z_{\mathrm{RL}}(14,4)=37$. Consequently the least threshold $M$ such that $z_{\mathrm{RL}}(m,4)=\lfloor(5m+6)/2\rfloor$ for every $m\ge M$ is $M=15$, using Chen and Chen's Theorem 1.1. This result does not determine $z_{\mathrm{SL}}(14,4)$, $z_2(14,4)$ or the general biquadratic SOS rank.

## Proof

1. An extremal dot skeleton has twenty dots. Thirty-eight selected edges would require a pairing of all thirty-six other cells.
2. On a full board, activate pairs using the recursive rules. Each pair imposes linear constraints on a rational array and costs at most three dimensions. At fourteen rows this leaves at least two dimensions; choose a nonzero solution with sum zero.
3. Groundedness forces the array to have rank one. An obstruction on two columns reduces its support to one horizontal pair on a double-dot row, whose two entries are equal. Their nonzero sum is a contradiction.
4. The positive certificate checks a thirty-seven-edge configuration obtained by deletion from the fifteen-row example in Figure 2 of Chen and Chen’s preprint.

See the [paper](paper.pdf) ([LaTeX source](paper.tex)). The upper bound does not depend on combinatorial enumeration, a SAT certificate, or numerical bounds for smaller boards. The earlier enumerations are retained as independent implementations of a different proof route.

## Prior and independent work

Chen and Chen gave the interval $[37,38]$ and already proved stabilization by 15. The subsequent works of [Lebedev](https://arxiv.org/html/2610.05442) and [Ouyang and Qi](https://arxiv.org/html/2610.22875) still leave the recursive-line value at $(14,4)$ undetermined. The [Marín–Qi–Ouyang blueprint](https://karlesmarin.github.io/blueprints/bsr-m-four/completo/index.html) also lists the interval; its main result concerns biquadratic SOS rank. A December 2026 search for the exact dimensions, the source arXiv identifier, problem number, and variants of the parameter name in scholarly and public indexes did not find an earlier resolution of this instance. This is not a claim of publication priority. OpenAI models assisted with exploring the problem, finding the rank obstruction, developing and checking the Lean formalization, and drafting the manuscript. The mathematical claims are stated separately from the exploratory computations.

## Lean

From the repository root:

```sh
lake exe cache get
lake build problems.zarankiewicz_rl_14x4.lean.main
```

| File | Result |
|---|---|
| [main.lean](lean/main.lean) | `zarankiewicz14 : PaperValue 14 37`, with each selected edge counted once. |
| [arrow_exact.lean](lean/arrow_exact.lean) | `exact14 : Exact 14 37`; `Packed.sixteen_le` excludes full admissible arrays with $m+6$ extremal dots below sixteen rows, and `Packed.loop_below_eighteen` forces a horizontal pair on a double-dot row below eighteen. |
| [arrow_rank.lean](lean/arrow_rank.lean), [arrow_terminal.lean](lean/arrow_terminal.lean) | Dimension bound and rank-one obstruction. |
| [witness.lean](lean/witness.lean) | `lower37 : Attains 14 37`, checked by the kernel. |

The five exported results are covered by the repository's axiom audit. The stabilization corollary additionally uses the eventual formula in Chen and Chen’s preprint; that formula is not assumed in the Lean exact-value theorem.

## Scripts

Run from this directory. The supplied programs need Python 3 and a C++20 compiler supporting the usual GCC bit builtins. No network or third-party Python packages are needed.

| Script | What it checks | Expected result |
|---|---|---|
| `python3 scripts/verify37.py` | Replays the certificate for the lower bound. | 37 edges, 468 insertions, 666 orthogonality obligations. |
| `python3 scripts/layers.py` | Checks the simultaneous closure rounds and an invalid full board. | 546 grounded rectangles in 15 rounds for the witness; the invalid board leaves 16 ungrounded. |
| `python3 scripts/replay.py controls --sanitize` | Regenerates tables and runs the small cross-checks. | All controls pass; the full exclusion is not run. |
| `python3 scripts/replay.py reference` | Runs the self-contained reference enumeration. | No full solution or terminal exception. |
| `python3 scripts/replay.py cross` | Runs the faster implementation using auxiliary tables. | No full solution or terminal exception. |

Full-run transcripts and machine information are in [data](data). The [audit notes](audit.md) describe additional controls and their scope. The deterministic control scripts are not substitutes for the full enumerations.

Detailed instructions for the earlier computational proof: [REPRODUCE.md](REPRODUCE.md). The analytic upper bound does not use these programs.
