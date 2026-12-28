# Website

Static pages, no dependencies. From the repository root:

```sh
python3 site/add.py            # bring in new problems, draw what is missing, rebuild and check
python3 site/build.py          # only rebuild the pages
python3 site/serve.py          # then open http://localhost:8765/site/
python3 site/test.py quick     # the data, the mathematics and the search, in seconds
python3 site/test.py           # everything, in Chrome and Safari; before a pull request
```

- Read [DESIGN.md](DESIGN.md) before changing how anything looks or moves.
- Written by hand: `src/` (text of the front door and of the five experiences), `assets/`, and `problems.txt` (field, year and plain question of each problem) `answers.txt` (the plain answer) and `results.txt` (the exact result, how it was checked, the earlier results that it extends and where it comes from: new, beyond earlier answers, proved again or a check).
- Generated from those and the problem pages: every `.html` file here and in `p/`, the compact `assets/site.css` from the readable `src/site.css`, and the individual JavaScript models in `assets/models/`. Do not edit generated files. The CSS build preserves strings, values and token-separating comments; a browser test compares the CSSOM before and after minification.
- `assets/objects.js` holds one object per problem, with its caption. `assets/solid.js` draws them with WebGL on the problem pages. Everything opens with pictures of them, made by `node site/draw.mjs` and kept in `assets/o/`; `heroes.txt` says where each large one goes. The 3D code is loaded only when somebody turns an object: the shared renderer and that single model, never the entire catalogue. The test compares every generated model against the complete original scene.
- `assets/find.js` is the search of the list. It reads `assets/texts.json`, the plain text of every README, which `build.py` writes.
- `assets/flat.js` draws everything flat: four of the experiences and the dots above the list. The fifth has a stage in space: `theatre.js` draws it with WebGL, `windows-view.js` says what stands on it, `windows-core.js` holds the rules of the board and `windows.js` tells the story.
- `src/index.html` is the front door. The builder gives it counts from the catalogue, a picture and an explicit random-experience action. It has its own image for shared links.
- `tests/minima_sat.py` reproduces the table of minima on the page of the triangles. It needs CaDiCaL or Kissat.
- `trees.py` reads the Lean code of each problem and writes `assets/t/<slug>.json`: the theorems, what each one uses and where each name leads. `build.py` puts the text of each file of code beside it, as `assets/t/<module>.txt`, and the page asks for one when somebody comes to a piece in it. The page `p/<slug>-proof.html` draws it, with `proof.js` (the code), `tree.js` (the mobile) and `climb.js` (the page).
- `threads.txt` has the threads that the text of a proof does not show, such as `h.trans`, as Lean finds them, and with a dash those that the text names and the proof does not use. After `lake build`, `lake env lean --run .github/trees.lean <modules> > rows.txt` and `python3 site/trees.py rows.txt write` bring it up to date; the Lean workflow fails when a thread is wrong or missing. `site/axioms.txt` contains exactly the headline axiom sets audited by Lean. To update it after changing a proof: `lake env lean .github/axioms.lean > axioms.txt` and `python3 .github/check_axioms.py .github/axioms.lean axioms.txt site/axioms.txt --write`. CI compares the whole file against actual Lean reports. A non-headline piece without a report is shown as not audited, not as axiom-free. The nails are the audited axiom set of the selected theorem (the union for a synthetic result).
- The font is Schibsted Grotesk, cut down to the characters in use; its licence is `assets/font/OFL.txt`.

## Tests

`python3 site/test.py` builds the site and runs everything on a server of its own; `test.py browser` runs only the tests with that name, and `test.py --help` lists the rest. It needs Python 3.12 with Pillow, Node 22 and Chrome, and Safari on a Mac. A second run asks again only the tests that look at something that has changed since they passed; `test.py again` asks all of them. [The workflow](../.github/workflows/site.yml) runs `test.py ci`, the part that does not depend on the speed of the computer, on every pull request that touches the site. One that touches only what the site reads, a README or `RESULTS.md`, runs `test.py quick` and `test.py published`. What moves is tested only on your computer, so run `test.py` before a pull request that touches `assets/` or `src/`.

- `check.py`, `check.js`, `core.js`: links, formulas, objects, the mathematics on the pages and the search.
- `small.py` builds a small invented repository with every rare case and compares it letter by letter with `small.txt`. After a change on purpose, `small.py accept` writes it again: read the difference.
- `play.mjs`, `browser.mjs`, `list.mjs`, `visitor.mjs`, `objects.mjs`: a visitor presses, drags, searches and goes back, in both themes and many widths.
- `drawn.mjs` writes down every order that the experiences give to their canvases, with a false clock, and compares it with `drawn.txt`: a radius that changes by one is seen. After a change on purpose, look at the pages and run `drawn.mjs accept`.
- `design.mjs` measures the contract. Each ✓ rule of DESIGN.md has a name, and a test with the comment `rule: name`; `check.py` fails when one is missing.
- `memory.py` knows what each test looked at when it last passed: its server writes down every file it is asked for. Nobody has to keep a list.
- `scale.py` builds the site with hundreds of problems.
- `looks.mjs` photographs every screen, and `looks.py` compares them with the accepted ones. After a change on purpose, look at the pages and run `test.py accept`. The photographs stay on your computer.
- `cover.py` lists the code that no test has run. Code that cannot be tested says why, in a comment `untested: why`.
- `mutants.py` writes small mistakes into a copy, one at a time, and lists those that no test notices. Changes that make no difference are in `same.txt`, with the reason. The round does it for the builder, the mathematics and the search; for what moves and is drawn it takes ten minutes, so it is by hand: `python3 site/test.py mutants`, best after changing a script.

## Publishing

When a commit on `main` passes its checks and changes something that the site shows, [the workflow](../.github/workflows/publish.yml) runs `python3 site/publish.py folder` and sends the folder to GitHub Pages. It can also be started by hand, from the Actions tab. Publication also checks that the catalogue is complete and that every historical GitHub blob/tree link resolves in the named Git commit. Site checking and publishing require a full Git checkout (not a shallow clone). The folder has the pages, the parts of `assets/` that they ask for, a picture of each page for the links that people share (`share.mjs`) and `sitemap.xml`; the tests, the sources and this file stay out.

- Before the first time: Settings, Pages, Source: GitHub Actions.
- If a run on `main` fails, its change is not public until it is run again, or until Publish is started by hand.
- The public address is `HOME` in `data.py`. With a domain of its own, only that line changes.
- The local server also has the site at `/loose-ends/`, as GitHub does, and shows `404.html` for an address that does not exist.
- `published.py` makes the folder and walks through it with nothing else at hand, so a file that is missing there is found before it is public.

## A new problem

The index uses one row per result group. Prefix the Verification cell with `lean:`, `lean-conditional:`, `lean-partial:` or `written:` according to the indexed result’s formal scope. Explain exact premises and paper-only conclusions in the README. A companion inherits the group’s origin and scope, and its own README gives its specific limitations. If an earlier development is covered by the same group, link its folder in the Extends column; its problem page remains available without a duplicate main row. Other links in the result or verification columns are citations, not companion assignments.

1. Add its folder to `problems/` and its line to `results.txt`. If the result is new, add its name and icon to `RESULTS.md` too, two problems per row; `check.py` says when the two lists do not agree. A local preview can be built before step 2, but the website tests and publication fail if the new problem is absent from the site.
2. Run `python3 site/add.py`. The page, the card, the filters, the links and the counts are made from the README. The field, the year and the names are guessed, and the title and the result stand in for the question and the answer.
3. Its line in `problems.txt` and `answers.txt` is marked as a draft: put the question and the answer in plain words, check the rest, and delete the mark.
4. Optional: give it an object of its own in `assets/objects.js`, and run `add.py` again. Until then it has the common one, a thread with loose ends.

### Scientific metadata and fonts

Signed paper citation titles, authors and dates come from the corresponding TeX
and linked PDF, not the original question's authors. Palomar submission bundles
are linked separately from confirmed, version-pinned registry records. The
repository DOI and the Lean/Mathlib versions come from their source files.

MathML uses an explicit system math-font stack, while missing text glyphs use
the existing system fallback. To check changes to the subset, run
`python3 site/font_subset.py` in a development environment with FontTools and
Brotli installed. `python3 site/font_subset.py --characters` emits the Unicode
list for `pyftsubset --flavor=woff2 --unicodes-file=...` when updating the two
original OFL variable fonts. The normal face should cover all Latin characters
in authored prose; the narrower italic face and miscellaneous mathematical
symbols may fall back. These tools are optional: publication uses only the
Python standard library.
