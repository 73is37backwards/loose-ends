# The recursive-line Zarankiewicz number on a 14-by-4 grid

**Source:** Zhiwei Chen and Yannan Chen, [Recursive-Line Zarankiewicz Numbers with Four Columns](https://arxiv.org/html/2609.11093v2#S5.SS1), Problem 5.1 (September 2026).

**Status:** Exact value by computer-assisted proof, with two exhaustive implementations. Not formalized in Lean and not independently peer reviewed.

An admissible configuration consists of disjoint singleton cells and disjoint pairs of cells. Its singletons form a largest rectangle-free set, and the selected edges satisfy the strengthened recursive rectangle criterion `RW3+` of [Löfberg and Qi](https://arxiv.org/html/2608.30555v3). The number $z_{\mathrm{RL}}(m,n)$ is the maximum total number of selected edges on an $m$-by-$n$ grid.

**Result:** $z_{\mathrm{RL}}(14,4)=37$. Consequently the least threshold $M$ such that $z_{\mathrm{RL}}(m,4)=\lfloor(5m+6)/2\rfloor$ for every $m\ge M$ is $M=15$, using Chen and Chen's Theorem 1.1. The computation does not determine $z_{\mathrm{SL}}(14,4)$, $z_2(14,4)$ or the general biquadratic SOS rank.

## Proof

1. A maximum singleton set has size 20: six rows carry the six distinct column pairs, and the eight other rows each carry one singleton. Thus 38 selected edges would require a pairing of all 36 remaining cells.
2. The manuscript translates `RW3+` into a closure on rectangle diagonals and proves that activation is local to one or two row components. At least one terminal component has more two-singleton rows than half as many one-singleton rows. Following its activation history gives a cut with at most two free ports, or a terminal case.
3. Two programs enumerate the qualifying components and all relevant completions. Neither finds a solution with 38. A separate certificate verifies the 37-edge witness, obtained by deleting a row and whole incident selected edges from Chen and Chen's published 15-row example.

Read [the paper](paper.pdf) ([LaTeX source](paper.tex)) for the complete reduction and the finite checks. The enumerators use different implementations but share the mathematical reduction; passing their controls is not a formal verification.

## Prior and independent work

Chen and Chen gave the interval $[37,38]$ and already proved stabilization by 15. The subsequent works of [Lebedev](https://arxiv.org/html/2610.05442) and [Ouyang and Qi](https://arxiv.org/html/2610.22875) still leave the recursive-line value at $(14,4)$ undetermined. The [Marín–Qi–Ouyang blueprint](https://karlesmarin.github.io/blueprints/bsr-m-four/completo/index.html) also lists the interval; its main result concerns biquadratic SOS rank. A December 2026 search for the exact dimensions, the source arXiv identifier, problem number, and variants of the parameter name in scholarly and public indexes did not find an earlier resolution of this instance. This is not a claim of publication priority. Construction and computational development received assistance from OpenAI GPT-6.3 Astra.

## Lean

The proof is not formalized in Lean. The exclusion of a 38-edge display is a statement about the finite exhaustive computation in the paper.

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

Detailed instructions: [REPRODUCE.md](REPRODUCE.md).
