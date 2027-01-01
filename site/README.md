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
- Written by hand: `src/` (the front door and the experience, each a whole text), `assets/`, and `problems.txt` (field, year and plain question of each problem) `answers.txt` (the plain answer) and `results.txt` (the exact result, how it was checked, the earlier results that it extends and where it comes from: new, beyond earlier answers, proved again or a check).
- Generated from those and the problem pages: every `.html` file here and in `p/`, one compact stylesheet per page type from the readable `src/site.css`, and the individual JavaScript models in `assets/models/`. Do not edit generated files. The CSS build preserves strings, values and token-separating comments; a browser test compares the CSSOM before and after minification.
- `assets/objects.js` holds one object per problem, with its caption. `assets/solid.js` draws them with WebGL on the problem pages. Everything opens with pictures of them, made by `node site/draw.mjs` and kept in `assets/o/`; `heroes.txt` says where each large one goes. The 3D code is loaded only when somebody turns an object: the shared renderer, one cacheable helper file and that single definition (under 2 KiB compressed), never the entire catalogue. The test compares every generated model against the complete original scene. Before the catalogue reaches 150 problems, audit the total bytes in both sizes and themes of AVIF pictures, check visual quality after compression, and review whether the image budget and storage strategy still hold. Repeat this review when adding substantial new sets of pictures. Keep the current pictures until an alternative passes visual and size checks.
- A problem without an object of its own opens with the figure of its proof: `figure.py` draws it from the theorems that `trees.py` reads, one file for each theme, into `assets/f/` (generated, not kept in git). One without a proof in Lean keeps the common object, a thread with loose ends.
- `assets/find.js` is the search of the list. It reads `assets/texts.json`, the plain text of every README, which `build.py` writes.
- `assets/flat.js` draws what is flat: the figures of the front door, the dots above the list and the parts of a proof.
- An experience is a page of its own, written whole in `src/` and listed in `experiences.json` with its picture. The gramophone (`src/circle.html`) lives in `assets/thread/`: `story.js` has the scenes and the hand, `view.js` the camera and the thread that writes, `letters.js` its alphabet, `core.js` the mathematics of the disc on top of `assets/circle-core.js`, `sound.js` what is heard, `prints.js` what is printed on the machine, and `machine.js` what the two engines share: `scene.js` draws it on WebGPU and `engine.js` on WebGL, which `circle.html?webgl` asks for by hand. `porch.js` wakes the same machine in the list, in the place of its picture, and hands it over to the experience; its two pictures are taken by `gramophone/still.mjs`, again whenever the machine or its place in the list changes. Its model, its light and its surfaces are made by the programs of `gramophone/`, whose first lines say how to run them: `model.py`, then `bake.py` inside Blender (twice: once for the machine and once for its tray), then `pack.py`. The page names the five files that it fetches, so that they travel early, carry their stamp and are published.
- `assets/gpu/` is the core for experiences on WebGPU, for this one and for the next. `core.js` has the numbers by name (`block`), the programs that say what they read and write (`pass`), the frame, and the time of every pass on the card (`G.clock(true)`, then `G.times`). `rays.js` builds a tree of boxes for each mesh in a worker, a small one over the pieces for every picture, and finds what a ray meets (`trace`, `blocked`). `light.js` has the materials' arithmetic and the rooms that light them. `lens.js` takes the noise away, gathers the picture over time at the size of the screen, and adds depth of field, glow, the film and the lines.
- To make another experience: its page in `src/` names the files of its engines in `data-gpu` and `data-gl`; its scene opens the core, gives its mesh to `Rays.grow`, writes its materials into the sheets that `Lens.make` expects (colour of what glows, how each point lies and how rough it is, how it has moved) and calls `calm`, `gather` and `finish`. `scene.js` is the example. Keep within what every WebGPU card has: 8 sheets and 8 lists that a program writes or reads, 32 bytes for each point drawn, and lists of numbers only of `vec4f`.
- What keeps the WebGPU engine light: rays are asked at every second point, like the squares of a chessboard, and the others in the next picture; the light that things send to each other is kept at their vertices, not at the points of the screen, a few thousand each time, and stops when all is still; a ray that hits something reads that light and asks for no other ray; rough things look at a room painted beforehand; programs compile side by side without stopping the page; and the tree of a flower is only measured again when the flower moves. Measure any change with the card at full speed, several pictures in a row and then `onSubmittedWorkDone`: at rest a browser slows the card down and the times mean nothing.
- How fast it feels is not what `requestAnimationFrame` says: a browser goes on asking for sixty pictures a second while the card falls behind, and they wait in a line of a third of a second. Measure from sending a picture to `queue.onSubmittedWorkDone()`, in Safari too, while the hand moves things and while another program uses the card; a card with little to do slows its clock, so 15 ms alone may be 6 ms at full speed. `G.free()` says whether a picture may be drawn now, `G.end(true)` counts it, and `G.ease(k)` gives the share of the points to draw. An experience says in `points` how many it needs at most; what is finer comes from gathering pictures, which believes a thin line for longer where nothing moves.
- What keeps the WebGL engine light: the machine is drawn small, each time a little moved, and gathered over time at the size of the screen (`GATHER`); at rest it is drawn every second time, and otherwise only the lines that have changed; shadows are drawn again only when something that throws them moves; a slow card gets fewer points, never blurred letters. Tried and left out, because they made it slower or no faster on an M4: one program for each material, no first pass for the depth, and `invalidateFramebuffer`.
- `src/index.html` is the front door. The builder gives it counts from the catalogue, and a picture. It has its own image for shared links.
- `trees.py` reads the Lean code of each problem and writes `assets/t/<slug>.json`: the theorems, what each one uses and where each name leads. `build.py` puts the text of each file of code beside it, as `assets/t/<module>.txt`, and the page asks for one when somebody comes to a piece in it. The page `p/<slug>-proof.html` draws it, with `proof.js` (the code), `tree.js` (the mobile), `layers.js` (where everything stands in the whole proof) and `climb.js` (the page).
- `threads.txt` has the threads that the text of a proof does not show, such as `h.trans`, as Lean finds them, and with a dash those that the text names and the proof does not use. After `lake build`, `lake env lean --run .github/trees.lean <modules> > rows.txt` and `python3 site/trees.py rows.txt write` bring it up to date; the Lean workflow fails when a thread is wrong or missing. `site/axioms.txt` contains exactly the headline axiom sets audited by Lean. To update it after changing a proof: `lake env lean .github/axioms.lean > axioms.txt` and `python3 .github/check_axioms.py .github/axioms.lean axioms.txt site/axioms.txt --write`. CI compares the whole file against actual Lean reports. A non-headline piece without a report is shown as not audited, not as axiom-free. The nails are the audited axiom set of the selected theorem (the union for a synthetic result).
- The font is Schibsted Grotesk, cut down to the characters in use; its licence is `assets/font/OFL.txt`.

## Tests

`python3 site/test.py` builds the site and runs everything on a server of its own; `test.py browser` runs only the tests with that name, and `test.py --help` lists the rest. It needs Python 3.12 with Pillow, Node 22 and Chrome, and Safari on a Mac. A second run asks again only the tests that look at something that has changed since they passed; `test.py again` asks all of them. [The workflow](../.github/workflows/site.yml) runs `test.py ci`, the part that does not depend on the speed of the computer, on every pull request that touches the site. One that touches only what the site reads, a README or `RESULTS.md`, runs `test.py quick` and `test.py published`. What moves is tested only on your computer, so run `test.py` before a pull request that touches `assets/` or `src/`.

- `check.py`, `check.js`, `core.js`: links, formulas, objects, the mathematics on the pages and the search.
- `small.py` builds a small invented repository with every rare case and compares it letter by letter with `small.txt`. After a change on purpose, `small.py accept` writes it again: read the difference.
- `play.mjs`, `browser.mjs`, `list.mjs`, `visitor.mjs`, `objects.mjs`: a visitor presses, drags, searches and goes back, in both themes and many widths.
- `drawn.mjs` writes down every order that the pages give to their canvases, with a false clock, and compares it with `drawn.txt`: a radius that changes by one is seen. After a change on purpose, look at the pages and run `drawn.mjs accept`.
- `design.mjs` measures the contract. Each ✓ rule of DESIGN.md has a name, and a test with the comment `rule: name`; `check.py` fails when one is missing.
- `memory.py` knows what each test looked at when it last passed: its server writes down every file it is asked for. Nobody has to keep a list.
- `scale.py` builds the site with hundreds of problems.
- `looks.mjs` photographs every screen, and `looks.py` compares them with the accepted ones. After a change on purpose, look at the pages and run `test.py accept`. The photographs stay on your computer.
- `cover.py` lists the code that no test has run. Code that cannot be tested says why, in a comment `untested: why`.
- `mutants.py` writes small mistakes into a copy, one at a time, and lists those that no test notices. Changes that make no difference are in `same.txt`, with the reason. The round does it for the builder, the mathematics and the search; for what moves and is drawn it takes ten minutes, so it is by hand: `python3 site/test.py mutants`, best after changing a script.

## Publishing

When a commit on `main` passes its checks and changes something that the site shows, [the workflow](../.github/workflows/publish.yml) runs `python3 site/publish.py folder` and sends the folder to GitHub Pages. It can also be started by hand, from the Actions tab. Publication also checks that every historical GitHub blob/tree link resolves in the named Git commit. Site checking and publishing require a full Git checkout (not a shallow clone). The folder has the pages, related assets, share images, `sitemap.xml`, the catalogue, feed and headline axiom evidence; the tests, the sources and this file stay out.

- Before the first time: Settings, Pages, Source: GitHub Actions.
- If a run on `main` fails, its change is not public until it is run again, or until Publish is started by hand.
- The public address is `HOME` in `data.py`. With a domain of its own, only that line changes.
- The local server also has the site at `/loose-ends/`, as GitHub does, and shows `404.html` for an address that does not exist.
- `published.py` makes the folder and walks through it with nothing else at hand, so a file that is missing there is found before it is public.

## A new problem

The index uses one row per result group. Prefix the Verification cell with `lean:`, `lean-conditional:`, `lean-partial:` or `written:` according to the indexed result’s formal scope. Explain exact premises and paper-only conclusions in the README. A companion inherits the group’s origin and scope, and its own README gives its specific limitations. If an earlier development is covered by the same group, link its folder in the Extends column; its problem page remains available without a duplicate main row. Other links in the result or verification columns are citations, not companion assignments.

1. Add its folder to `problems/` and its line to `results.txt`. If the result is new, add its name and icon to `RESULTS.md` too, two problems per row; `check.py` says when the two lists do not agree. With no more than that it is already in the list, in the search and on a page of its own, with what the repository says of it: its title, its exact result and the figure of its proof. Field, year and names stay empty, and the build names the problems that are so. The steps below make its card complete. A result that must stay off the site for now goes in `held.txt` with the reason: its README is still read and checked, and it is not shown until that line is deleted.
2. Run `python3 site/add.py`. It starts the lines of the problem in `problems.txt` and `answers.txt`. The field, the year and the names are guessed, and the title and the result stand in for the question and the answer.
3. The year in `problems.txt` is that of the first names, who asked the question that is answered. Who asked something else, or in another year, comes after a semicolon with a year of its own: `Kominers; Lassak (2005)`.
   Its line in `problems.txt` and `answers.txt` is marked as a draft: put the question and the answer in plain words, check the rest, and delete the mark. Until then, its page and its card say that the page is automatic and that nobody has reviewed it.
4. Optional: give it an object of its own in `assets/objects.js`, and run `add.py` again. Until then it has the figure of its proof.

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

The proof reader links to the deployment’s own `axioms.txt`, byte-identical to the report inventory compared against Lean in CI. A missing row is not audited, not axiom-free.

### Public catalogue and audit files

- `catalogue.json` contains schema version 1 and one `problems` record per page,
  sorted by slug. Each has a canonical URL, title, question, answer, field
  (nullable), outcome, full status, source year and proposer (nullable), the origin and
  verification keys defined in `data.py`, the README's authorship line including
  any restrictions (null if unsigned), and the extending result's slug or null.
  Neither the proposer nor curator is inferred to be the author.
- `feed.xml` is an Atom feed of catalogue updates, not an announcement of
  mathematical priority. A stable page URL identifies each entry. `updated`
  is the latest committed change to the problem README, Lean sources or its
  catalogue rows (UTC, first-parent history), not the year the question was
  posed, the date a proof was discovered, or the time the site was built.
  Ties use slug order. Archives without Git history produce a readable
  catalogue with null dates and no feed; publish from a full checkout.
  Standalone previews of new uncommitted records likewise leave the date
  unknown and omit the feed entry.

### Kernel export and source navigation

The Lean job keeps `lean-graph-<commit>` for seven days. The JSON for each
module comes from its own explicit `importAll`: constant names, kinds,
repo-local dependencies (including generated/private constants), compiler
source ranges where available, and transitive axiom sets. Each raw module has
a checksum, its source file hash, the commit, and toolchain in the manifest.
The central axiom report is checked independently; helper nodes in the
public reader still do not claim a headline audit.

To use the downloaded, unpacked artifact at the **same commit**:

```sh
LEAN_SITE_GRAPH=/absolute/path/to/lean-graph python3 site/build.py
```

This gets the reader's theorem-to-theorem edges from the compiled constants,
not `threads.txt`. Source parsing is still used for the readable projection,
snippets and links inside them. A mismatched commit, toolchain, changed source,
corrupt module or missing theorem fails the build. Without the artifact the
offline build keeps the checked source-plus-corrections path. Do not delete
`threads.txt` until the complete export has been independently replayed and a
durable replacement is available to source-only checkouts.

### Front-end budgets

Every page gets **one** stylesheet. Its 11 KiB gzip limit, readable source
CSSOM equivalence and glyph coverage are checked. Experiences omit the
proof-reader rules; reference pages omit the interactive story sections.
The inventory is tied to both WOFF2 files by SHA-256. New characters needing
fallback are reported; preserve correct spelling and review rather than
alter a name to fit a font. MathML and code have their own font stacks.

For local review, `python3 site/serve.py 0` prints a free loopback address
without stopping another preview. To check growth beyond the normal
400-problem fixture, also run `SITE_SCALE_N=500 python3 site/tests/scale.py`.

### Audit checklist

These gates check how a result is represented, not its mathematical validity or priority.

| Roadmap | What protects it |
| --- | --- |
| F0.1–2: classification and credit | Explicit scope and inherited origin are checked against the catalogue and audit imports; signed PDFs, including both Erdős #835 papers, link individually. Partial/conditional coverage is visible before a disclosure. |
| F0.3: entry and navigation | The brand is a home link, random is an explicit action, and the share image belongs to the home page. |
| F0.4: publishing parity | Metadata and blockquote fixtures, historical object checks, matched SwiftShader flags and two-sided dependency checks. |
| F1.1: evidence | Reader guide, selected-declaration axiom sets, real deployment-local report, toolchain pins and distinct registry vs submission links. |
| F1.2–3: reading and input | Signed-paper metadata, exact clipboard text, native disclosures, rail visibility, graph/finder keys, artwork-only interaction, reduced motion and keyboard focus, including no-JS fallbacks. |
| F1.4: source and payload | Readable source CSS, per-page CSSOM parity, glyph inventory and 11 KiB budgets; readability changes must preserve output or have a reviewed visual delta. Some older JavaScript remains compact. |
| F2.1: compiler graph | Direct export and strict exact-commit build mode are available. Removing the default source-only corrections and claiming a cold-build speedup requires a durable, complete independently replayed archive and timing comparison. |
| F2.2: model cost | One lazy scene per page, cacheable common helpers; generated scenes must match the source, without fetching a catalogue of models. |
| F2.3: interoperability | Schema-checked catalogue and validated Atom from committed data; offline builds never invent dates. Validated source tables stay separate rather than introducing a speculative data migration. |

Private declarations with the same source name in separate files retain their owning module in the graph and reader URL. Legacy name-only thread corrections cannot certify such homonyms: ambiguous keys are not used in the offline graph. For a problem with colliding declarations the TSV check uses module-qualified identities, and reports any missing corrections with those identities. A compiler artifact keeps the raw declarations and their separate edges. The offline source links resolve homonyms only in their own file.
