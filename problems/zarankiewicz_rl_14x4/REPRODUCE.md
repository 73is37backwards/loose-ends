> **Historical computation.** The current [paper](paper.pdf) replaces the exhaustive upper-bound calculation with an analytic proof. These instructions reproduce the earlier computation; its original manuscript is [archived at the computational commit](https://github.com/userfypp/loose-ends/blob/6c62725c1d745802bf4499cac15d0c2a413355c6/problems/zarankiewicz_rl_14x4/paper.pdf).

# Reproducing the 14 × 4 recursive-line calculation

The earlier computation used a short certificate for the lower bound. Its upper bound depended on the coverage argument in §§4–7 of the archived manuscript linked above and the exhaustive computation in §8. The archived transcripts are audit records, not stand-alone negative certificates. If you have time for only one large run, use `reference`.

All commands below start in the directory containing `paper.tex`. No network access, model, solver, external dataset, or Python package is required. The C++ computations were run on Linux x86-64 with GCC 14.2.0. Use Python 3.10+ and a C++20 compiler supporting the GNU bit-count and trailing-zero builtins. The cross-check also uses the GNU `bits/stdc++.h` header. Keep both Python and C++ assertions enabled. Use a temporary directory on a filesystem that permits running compiled programs.

## Shortest audit path

```sh
sha256sum -c MANIFEST.sha256
python3 scripts/verify37.py
python3 scripts/layers.py
python3 scripts/replay.py controls --sanitize
python3 scripts/replay.py reference
```

The Python driver checks the computational manifest, both archived source digests, exit records and pairs of transcripts. It builds in temporary directories, using `g++` unless `CXX` specifies another compiler. It compares all reported counters, dropping only elapsed times and checkpoint messages. A difference, even one caused by different tie-breaking between equivalent column profiles, warrants inspection. Nothing in that comparison substitutes for rerunning the search.

The commands `python3 scripts/replay.py cross` and `python3 scripts/replay.py all --sanitize` run the auxiliary search alone or the controls and both searches, respectively. The sanitizer option applies only to the small closure-kernel tests, **not** to either full search. The controls are recorded in [data/controls.txt](data/controls.txt), with the interpreter path printed as `python3`.

### Lower bound

- [lower37.json](data/lower37.json) uses 0 for each separate dot, −1 for a hole, and two occurrences of each positive label for a pair. It is the display printed in Proposition 3.2, obtained by deleting the eighth row and both incident pairs from the 15-row example of [Chen and Chen, Figure 2](https://arxiv.org/html/2609.11093v2).
- [proof37.json](data/proof37.json) gives 468 ordered substitutions. A cell in row *r*, column *c* has address `4*r+c` with both indices starting at zero. In a triple `[x,y,z]`, the selected pair `xy` is already identified and the symbol for `yz` is grounded. This allows the symbol for `xz` to be inserted. The first 78 of 546 rectangles are seeds. [verify37.py](scripts/verify37.py) checks every premise, requires exhaustion of the unknown rectangles, and rejects a truncation, duplicate step and malformed step. The 666 class-pair obligations are implied by this exhaustion, not separately guessed.
- [layers.py](scripts/layers.py) independently recomputes the simultaneous stages in (1), without reading the substitution trace. It also checks [false38.json](data/false38.json): all 18 pairs are identified, but **16 rectangles remain ungrounded**. This is a negative control, not a higher lower bound.

### Reference upper bound

Only [referee.cpp](scripts/referee.cpp) and the compiler are needed for the computation itself:

```sh
work=$(mktemp -d)
g++ -std=c++20 -O3 -march=native scripts/referee.cpp -o "$work/referee"
"$work/referee" 14 18 > "$work/stdout.txt" 2> "$work/stderr.txt"
status=$?
printf 'exit status: %s\n' "$status"
wc -c "$work/stdout.txt"
tail -1 "$work/stderr.txt"
```

Use exactly 14 rows and a vertical-pair limit of 18 (unrestricted). Do not change the row limit above 14: fixed arrays are dimensioned for this problem. The executable constructs the completion lists itself. It reads no catalogue, earlier Zarankiewicz bound, or saved frontier.

An exclusion requires exit status zero, empty standard output, no witness or terminal alert and a complete closing line with these fields, up to elapsed time:

```text
DONE up to 14 vertical<=18 candidates 396343605 states 30249492 cuts 7879993 endings 75906979 identities 951976 complete 0 oversize 0 t 2277.8
```

A missing `DONE`, interruption, resource failure, assertion failure, or any positive diagnostic is **not** an exclusion. `OVERSIZE` denotes a retained terminal component of the kind that the proof must exclude, not necessarily a full solution. `HIT!` prints a successful board and exits with status 42. A zero value of `complete` alone is not sufficient.

- [referee-run.txt](data/referee-run.txt) records the unmodified executable. The [metrics](data/referee-metrics.json) give the compile and run commands, compiler, source digest, exit code, wall time (2,278 s) and peak resident memory (2,285,112 KiB, about 2.18 GiB). Reserve extra memory above that peak.
- The seven `outside-P` lines give the one-port and two-port counts in Calculation 6.2 of the archived computational manuscript. Of 1,063 total patterns, none uses more than three outside double-dot rows.
- A progress label `n.g` means row count and cycle rank. `generated`, `hereditary`, and `unique` refer to that level; `cuts`, `tails`, `identities`, and `oversize` are cumulative. Absent levels made no calls to the state-admission routine. For Tables 1 and 2 of the archived computational manuscript, read `unique` and take differences of the cumulative counters, respectively. The 30,249,492 states include prefixes, whereas 75,906,979 counts completed boards tested at cuts. Neither figure counts isomorphism classes.
- [referee-checkpointed.txt](data/referee-checkpointed.txt) records the separate instrumented execution. All 57 non-checkpoint lines agree after removal of timing fields. The unmodified reference run did not need this mechanism.

### Optional restartable run

Start in a fresh directory, not beside the archived sources:

```sh
resume=$(mktemp -d)
cp scripts/referee.cpp scripts/checkpoint.py scripts/checkpoint.inc "$resume/"
(cd "$resume" && python3 checkpoint.py && ./referee_resume 14 18)
```

The wrapper validates the reference source digest and adds saving and restoration around the level loop. It writes one binary fragment per level under `levels/` and regenerates the cache of column orientations as needed. Repeat `(cd "$resume" && ./referee_resume 14 18)` to continue on the same machine and build. Only use fragments from your own run. Header, prefix, length, checksum and consistency tests detect accidental damage; they do not prove that saved states were honestly generated. To rehearse, set `STOP_AFTER=7.3` for the first invocation only. That intentional pause has status zero but no `DONE` and proves nothing.

## Additional checks

### Second implementation

[grammar4.cpp](scripts/grammar4.cpp) was developed first. It uses a disjoint-set structure for the fact graph and keeps possible assignments of ports rather than fixing all dot types in advance. It shares the component reduction with the reference search, so agreement is not an independent proof of coverage.

Run `python3 scripts/replay.py cross`. It regenerates and byte-compares both tables before invoking the engine. For a manual portable run:

```sh
cross=$(mktemp -d)
cp scripts/grammar4.cpp data/ppcodes.txt data/tails.txt "$cross/"
(cd "$cross" && g++ -std=c++20 -O3 grammar4.cpp -o grammar4 && ./grammar4 18 14 50000000)
```

Here the argument order is different: vertical limit, largest row count, then object limit. The limit was not reached: 2,483,968 objects, 659,605 groups of completions, 6,283,643 candidate completions, 4,643,443 passing the preliminary filters, 76,749 with all pairs identified, no complete board, no exceptional terminal component. The [portable run](data/grammar4-run.txt) took 730 s and used 1,011,792 KiB peak RSS ([metrics](data/grammar4-metrics.json)). The [native run](data/grammar4-native.txt) agrees after removing timings. These counts need not equal those of the reference program.

For this cross-check only:

1. Each ungrounded component of the fact graph must touch an available port. Otherwise no future pair can supply a first substitution or complementary seed in that component.
2. On two columns, suppose a nonempty alternating path of vertical pairs has dots at both unpaired ends. Retain the path and the double-dot row on these columns. This is a complete-edge deletion. Between that row and the path, substitution stays within the path in the same column, and rectangle transfer cannot reach a line or an initial seed. Thus the two ends cannot both be dots.
3. Deleting all single-dot rows and incident pairs leaves one of the 473 admissible partial matchings on the six double-dot rows. If the completed graph has *K* internal pairs on those six rows, the mixed count is 12 − 2*K*, so the count internal to single-dot rows is 6 + *K*. The catalogue [ppcodes.txt](data/ppcodes.txt) enforces compatibility, and [tails.txt](data/tails.txt) tabulates completions generated via that catalogue. The reference engine uses **neither** file.
4. Deleting *d* fully paired single-dot rows with *r* pairs internal to them leaves 38 − 4*d* + *r* selected edges on a limited board. For *d* from 1 to 8, [Chen and Chen, Table 1](https://arxiv.org/html/2609.11093v2) therefore gives respective caps 1, 2, 3, 5, 6, 7, 9, 10 on *r*. These external values are not needed by the reference engine.

### What the controls test

- [checker.py](scripts/checker.py) is a Python rectangle implementation. [kernel_controls.py](scripts/kernel_controls.py) builds temporary test drivers using the actual `Rules` and `Known` definitions, without altering the archived programs. For the latter, the driver supplies the hole seeds needed to test an incomplete board. All three methods agree on the numbers of unresolved rectangles and unmerged pairs for the two 14-row examples and all 10,395 perfect matchings on the free cells of the six double-dot rows. None of those matchings is admissible; eight nevertheless identify every pair.
- [stress.py](scripts/stress.py) tests malformed examples, an ungrounded cycle, the essential third row in the vertical obstruction, 160 relabellings, and the 140,152 partial matchings on the 12 free double-dot cells. The accepted counts by number of pairs are 1, 30, 204, 232, 6, 0, 0. [pp_structure.py](scripts/pp_structure.py) compares a structural description with the actual 473-element set. [prefix.py](scripts/prefix.py), [graph.py](scripts/graph.py), and [tails.py](scripts/tails.py) support these tests and the two auxiliary tables.
- [reframe.py](scripts/reframe.py) compares the closure with a search for a closed residual set and an exact finite walk calculation on 6,972 small displays without a rectangle of dots. Activating all pairs prematurely would give 1,102 false positives.
- [audit_components.py](scripts/audit_components.py) and [audit_frontier.py](scripts/audit_frontier.py) instrument copies of both generators for small exact orbit-set comparisons. On three rows with one double-dot row and two single-dot rows, two completed orbits survive; on four rows with two of each, none survive. The diagnostic deliberately includes the three-row boundary case normally omitted by the cut. For connected three-row states with a double-dot row and open ports, 54,680 possibilities give 120 eligible records and six orbits. Both generators match the actual orbit sets, not just their sizes.
- The `*-no-vertical.txt` transcripts are restricted runs using `./referee 14 0` and `./grammar4 0 14 1500000`. The `*-ubsan.txt` transcripts use `g++ -std=c++20 -O2 -D_GLIBCXX_ASSERTIONS -fsanitize=undefined -fno-sanitize-recover=all` and the smaller runs `./referee 7 18` and `./grammar4 0 14 1500000`, with the two tables for the latter. They test code paths, not the entire upper bound.

## Manuscript and scope

With a standard TeX Live installation providing AMS classes, Latin Modern, `booktabs`, `geometry`, `microtype` and `hyperref`:

```sh
build=$(mktemp -d)
pdflatex -no-shell-escape -halt-on-error -output-directory="$build" paper.tex
pdflatex -no-shell-escape -halt-on-error -output-directory="$build" paper.tex
```

The reference program is part of the earlier computational argument, not the current analytic proof. A successful replay reproduces those earlier checks; it does not, by itself, rule out errors in the specification or implementation. The result is for the strengthened recursive-line parameter alone; the eventual threshold also uses Chen and Chen's Theorem 1.1. No upper bound of 37 for the signed, second-order or unrestricted sum-of-squares problem is implied.

The manifest lists the manuscript, the README and this guide, the Lean files, and the supplied computational artifacts. Verify it on an unmodified checkout before running anything. To refresh existing entries after reviewing an intentional change, run `cut -c67- MANIFEST.sha256 | xargs -d '\n' sha256sum > MANIFEST.sha256.new` and review the new file before replacing the old one. Do not refresh it merely to suppress a failed integrity check.
