# Verification notes

The component and search coverage checkpoints below describe the earlier
computational route. The current upper bound is analytic and does not
need an exhaustive search.

These checks supplement the argument in the paper. They do not replace the proof of coverage, and the two exhaustive programs do not count isomorphism classes.

## Coverage checkpoints

1. **Maximum base.** With singleton row counts $d_i$, at most six unordered column pairs can occur, so $\sum_i\binom{d_i}{2}\le6$. For $d=0,1,2,3,4$, $d\le1+\binom d2$ with equality only at 1 and 2. Equality at 20 therefore forces six distinct two-singleton rows and eight one-singleton rows. A 38-edge solution leaves no holes.
2. **Closure and deletion.** Every threshold decision concerns the prescribed value of a pair of cells. Closing a rectangle determines the other diagonal's prescribed value, including when those two values differ. When whole selected edges are removed, an occupied diagonal whose opposite diagonal loses a cell becomes an initial fact. A substitution introducing a retained cell can use only a retained mate if that cell belongs to a selected pair. These observations justify the hereditary test; deleting just one half of an edge is not a permitted pruning argument.
3. **Component frontier.** A transfer keeps the same two rows; a substitution moves one endpoint only within its active component. Before the first grounded fact on a path, there is no way to involve an extra component. A complementary activation uses exactly two rows and merges at most two components. An internal single or double activation increases the cycle rank by one or two, and a merge gives the sum of ranks or that sum plus one. Thus the first rank at least four on the history of the selected terminal component is four or five. If the frontier has zero ports, it is that terminal component itself (it cannot receive another selected pair). A rank-four frontier with a port has seven or eight one-singleton rows; a rank-five frontier has eight and zero ports.
4. **Tails and relabeling.** The outside one-singleton row, when present, is considered in all four positions for its singleton. The unused two-singleton signatures prescribe every other outside row. The outside matching recurses on the least unmatched slot and all its possible mates, including distinguished ports. The pruning test removes all pairs through ports, keeps every exterior complete pair selected so far, and restores the entire two-singleton base. Every completed candidate is tested from the start, without assuming any pair has already been resolved. In the merge recurrence one side has all 24 column orders (exact duplicates only may be removed). A row-renumbering code records mates, one-edge marks and unfinished cells, so equality cannot conflate two nonisomorphic labeled states.
5. **Machine boundaries.** The primary checker uses four-bit blocks in 16-bit masks, 56 cell positions in 64-bit masks, and 64 subsets of the six pair signatures. A connected partial state spans at most 14 rows. Appending absent two-singleton rows cannot exceed this, because the number of one-singleton rows is at most eight. Every completed tail uses at most sixteen slots, hence at most eight of the nine allocated pairs. Bits on equal columns and on equal rows are never unresolved. No floating-point value enters a search decision. In the release invocation the vertical-pair filter is disabled.

## Independent local control

The scripts `audit_deletions.py`, `audit_referee.cpp`, and `audit_worklist.py` test the actual bit-mask closure from `referee.cpp` rather than a reimplementation of that C++ routine. Each of the $2^{17}$ complete-pair deletions from the positive witness must be accepted. Both rewires of each choice of two pairs and one known invalid full board are additionally checked against a separate queue of facts on individual occupied cell pairs. There are 273 such controls; 260 are rejected. The programs agree on the exact number of unresolved identities, not merely on the Boolean answer. The full negative control is not a candidate for the theorem. The run used GCC's undefined-behavior sanitizer; the full exhaustive searches were not run under this sanitizer.

The same instrumented checker and Python worklist agreed on all 140,152 partial pairings of the twelve nonsingleton cells in the six two-singleton rows. The accepted counts by cardinality are `[1, 30, 204, 232, 6, 0, 0]`. This verifies the table used by the faster search without reading it as input. Run `audit_core.py` after building the same C++ harness.

## Full reproduction (23 December 2026)

Both archived exhaustive implementations were rebuilt and run to completion
with the supplied reproduction driver. All reported counters matched the
archived transcripts exactly after excluding timing and checkpoint messages.
The reference run `referee 14 18` generated 396,343,605 candidates,
30,249,492 states, 7,879,993 cuts, 75,906,979 endings and 951,976 identities;
it reported zero complete and zero oversized candidates. The grammar-four
cross-check reported 2,483,968 objects, 659,605 groups, 6,283,643 attempts,
4,643,443 partial-pair passes and 76,749 resolved configurations, with zero
complete or oversized candidates. These are counts of the respective
searches, not counts of distinct isomorphism classes. Neither search is
needed for the current analytic upper-bound proof.
