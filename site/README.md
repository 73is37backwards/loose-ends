# Website

Static pages, no dependencies. From the repository root:

```sh
python3 site/add.py                            # bring in new problems, draw what is missing, rebuild and check
python3 site/build.py                          # only rebuild the pages
python3 -m http.server 8765 --bind 127.0.0.1   # then open http://localhost:8765/site/
node site/tests/check.js                       # mathematics shown on the pages
python3 site/tests/check.py                    # links, formulas and objects
node site/tests/browser.mjs                    # layout, keyboard and speed in Chrome; needs the server
node site/tests/design.mjs                     # the visual contract, DESIGN.md; needs the server
```

- Read [DESIGN.md](DESIGN.md) before changing how anything looks or moves.
- Written by hand: `src/` (text of the three experiences), `assets/`, and `problems.txt` (field, year and plain question of each problem) and `answers.txt` (the plain answer).
- Generated from those, `RESULTS.md` and the problem pages: every `.html` file here and in `p/`. Do not edit them.
- `assets/objects.js` holds one object per problem, with its caption. `assets/solid.js` draws them with WebGL on the problem pages. Everything opens with pictures of them, made by `node site/draw.mjs` and kept in `assets/o/`; `heroes.txt` says where each large one goes. The 3D code is loaded only when somebody turns an object.
- `assets/find.js` is the search of the list. It reads `assets/texts.json`, the plain text of every README, which `build.py` writes.
- `assets/flat.js` draws everything flat: the three experiences and the dots above the list.
- `tests/minima_sat.py` reproduces the table of minima on the page of the triangles. It needs CaDiCaL or Kissat.
- The font is Schibsted Grotesk, cut down to the characters in use; its licence is `assets/font/OFL.txt`.

## A new problem

1. Add its folder to `problems/` and its line to `RESULTS.md`, as always.
2. Run `python3 site/add.py`. The page, the card, the filters, the links and the counts are made from the README. The field, the year and the names are guessed, and the title and the result stand in for the question and the answer.
3. Its line in `problems.txt` and `answers.txt` is marked as a draft: put the question and the answer in plain words, check the rest, and delete the mark.
4. Optional: give it an object of its own in `assets/objects.js`, and run `add.py` again. Until then it has the common one, a thread with loose ends.
