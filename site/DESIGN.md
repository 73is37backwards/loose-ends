# Visual contract

The rules every page follows. Each one marked ✓ has a name, and a test in `tests/` that says it checks that name; `python3 site/test.py` runs them all. A change that breaks a rule is a mistake, or it changes this file first.

## Idea

The site is made of points, lines and flat paper, like the mathematics in it. Nothing glows. Colour is a plane, never a gradient. The objects in space are the exception that is made on purpose: they have light and volume, and on [the front door](#the-front-door) they float. Elsewhere nothing floats as decoration.

## The journal page: order of attention

Use these acceptance criteria at the narrowest width first, before adding a
second column.

1. **Question, then answer.** One question is the only H1. Give the outcome
   in words; show whether the result was already known, what Lean actually
   covers, and whether it is signed. Do not make a visitor expand a panel or
   interpret a colour to discover that a proof is partial or conditional.
   The short answer comes before the formal statement, then prior work and
   verification. State a limitation beside the claim it limits.
2. **Sources beside the article.** Keep the reading measure at most 45rem;
   put the origin, verification coverage, authorship, source, proposer, year,
   exact status and registry facts in an always-open rail beside the text
   (below the article on narrow screens). A sticky rail is allowed only if it
   fits **whole** below the header. Otherwise let it scroll with the document.
   No inner scrollbar for a facts list, hidden final link or sticky overlay
   covering a focused element.
3. **Evidence, then further reading.** Name each paper and each development
   honestly; a submission bundle is not a registry acceptance. Citation
   controls belong to signed papers and keep any restriction in the README's
   author line. A repository DOI never becomes a paper DOI. Each BibTeX block
   sits in a framed flat box with its copy action integrated in its bar, intact
   with JS off, and only multiple papers are separated by a rule. Wrap long
   identifiers visually without changing copied text. Related problems show
   a full-width row of cards in the catalogue style, ranked by relation.
   Separate the closing authorship/priority notice from repository and policy
   links.

### Interaction and release checks

- Use the existing paper/ink palette, field tint, grid and rule weights. Give
  every disclosure a visible label and open/closed cue. Use native links for
  destinations and native buttons or summaries for actions; a tab stop is for
  something the reader can do. Follow `target-size` below, leave space
  between neighbouring actions, and never rely on hover for meaning.
- Keep keyboard navigation limited to intentional app shortcuts (search inputs,
  Escape, arrow keys, `/` and `?`) without browser Tab-focus cycling or global
  blue focus outlines; search fields show an inset ink border on focus.
  Clipboard success or failure is announced once without widening the toolbar or
  moving focus. If clipboard access fails, the original text is still selectable.
- A proof viewer opens on the selected declaration with the whole-proof
  dependency DAG active by default and the piece-by-piece mobile beside it.
  Keep a compact route back to the problem accessible at all sizes, and place
  the verification scope, exact axiom audit, colour legend and keys inside the
  Guide disclosure. Group file, dependencies, search and navigation by purpose
  without stacking redundant header rows over the code. Selected, disabled and
  focused are distinct states.
  For a reported declaration show the exact set (including an explicitly
  empty set). For a synthetic root label the union of reported heads; if a
  report is absent, mark it unknown. The link opens evidence included in the
  same deployment, not a moving GitHub branch.
- An object is a captioned, readable poster before it is interactive. Focus
  or a deliberate turn may activate it; offscreen objects, a menu hover,
  scrolling text or loading a page do not justify downloading the whole
  collection. Load only shared drawing code and the selected definition.
  Pointer and keyboard controls must not consume normal page scrolling away
  from the active object. Reduced motion removes unrequested movement; it
  does not take away the reader's ability to turn the object deliberately.
- Review a long formula, a conditional unsigned result, a signed result
  with multiple papers, and both audited and unaudited proof pieces. Try
  light/dark, keyboard only, touch portrait (including 320px), short
  landscape, reduced motion, print and disabled JavaScript. Check focus,
  containment and actual network requests, not only screenshot dimensions.
  Run preview and isolated publication checks; verify that an evidence or
  metadata link serves the advertised file, not a styled 404.

## Shapes

- ✓ `shapes` Two shapes only: straight corners and circles. No rounded rectangles.
- ✓ `shadows` No shadows, except under a menu that is open over the page.
- ✓ `control-line` A control is a flat tonal plane (`var(--tint)`) with no resting bottom bar. Pointing at a secondary button fills it from below in ink; a primary filled button drains to its flat tint. What is chosen stays filled.
- The search reads the whole text of every problem, forgives slips of the pen, and puts the best match first. ✓ `search-reason` A card that is there for something it does not show says what, in the place of its year and names, and the words that were found are marked.
- ✓ `one-order` Any drawing with many see-through shapes goes to the graphics card in one order. Safari paints them too slowly one by one.
- ✓ `map-lens` On the map of shapes, the lens goes with the mark as if both were one piece. It turns around the mark only where it would be cut or, once the hand rests, where it hides a red point; so at rest it is always whole and never lies on a red point.
- ✓ `map-border` Nothing is painted outside the border of the map, and two red points never touch.
- ✓ `map-name` The name of the edge lies whole on the strip it names, away from the lens, and goes with the map.
- ✓ `map-pace` A view that travels is in the same place after the same time, on a screen of 60 or of 120 frames a second.
- ✓ `aim` What grows under the pointer is what a click takes. The zone that answers and the zone that acts are one, and much larger than the drawing of the point.
- ✓ `word-still` The word of a control never moves. Pointing uses ink and background only, never another colour.
- ✓ `mark-still` The mark of a selector moves only when somebody chooses. When a page opens it is already in its place.
- ✓ `mark-fits` The mark of a selector covers the chosen word exactly, to the fraction of a pixel, also under the pointer.
- In a tray the line rises to 8px under a word that is pointed at and not chosen; only the chosen word is filled.
- ✓ `top-bar` Everything in the top bar is 40px tall and stands on one line: the name, the sections and the theme. The section that is open is filled, like any chosen word.
- In an experience every button rests on the flat tint, and the one that does the task comes first in its row. Elsewhere a group has one filled button at most: the step we suggest inside the site.
- ✓ `files-line` A paper, a proof and the files are always lines, on every page. On the page of a problem only “Play with it” is filled.

## Colour

- The seven field tints are backgrounds. Blue, gold and red are for the drawings; green means “fits” or “proved”.
- ✓ `full-row` The rows of filters begin and end exactly with the search field above them.
- ✓ `contrast` Text has a contrast of 4.5 or more in both themes.

## Space

- ✓ `grid-4` Margins, padding and gaps are multiples of 4px. Between parts: 8, 16, 24, 40, 72, 128.
- ✓ `in-page` Nothing leaves the page sideways, down to 320px: texts, buttons and fields keep the margin of the page, words stay inside their card and their button. The page hides what sticks out, so its width proves nothing.
- ✓ `text-clear` Text never covers a drawing, not even with the empty part of its box, at any window size.
- ✓ `card-margin` In the list, a drawing stays 16px or more away from every edge of its card, also when the card is pointed at.
- ✓ `ink-centre` A number in a circle is in the middle by its ink, not by the box of its letters. Every canvas uses `Flat.label` for that.
- A chart keeps a margin wide enough for its marker, and every line has its name at its end. ✓ `chart-names` The marker of a chart never covers a name: the names make way for it. No name covers another. Dotted lines are made of round points at equal distances along the curve.
- ✓ `label-gap` A number beside a point keeps the same gap when the point grows. The ring of a chosen point counts as part of it.
- ✓ `target-size` Everything that can be pressed is 40px tall or more. Exceptions: the points of a drawing (26px), the names in a menu of more than 24 (32px) and “Clear all” and the names in a piece of code, which are words in a line of text.
- ✓ `formula-place` The text of a problem is one column of 45rem: the answer in large letters, the exact statement in grey, then the sections. A formula on its own line starts 24px in, on the left, never in the middle, and is never cut on a computer. Nothing is said twice on a page.
- ✓ `number-table` A table of numbers is open: equal columns, one thin line under its heads, no other lines and no striped rows. The numbers that answer the question are larger, never bold. The column that is being played is filled, and only that one; when it changes, the fill slides to the new one. It starts with the tray that chose it and, because it goes farther, takes longer (.56s).
- ✓ `claim-table` In the table of what is certain every other row has a fill, and no text comes nearer than 12px to its edge. On a phone each claim takes the whole width, with its status and its link under it.
- ✓ `formula-shape` One way to write each thing. A quotient has a bar; the slash stays only in exponents and indices, inside another fraction, between two sets and, in a line of text, inside brackets. The parts of a fraction in a line are four fifths of the text. Roots over letters are equally high whatever the letters are, nothing is left empty after a root, and brackets grow with the fraction between them. `tex.py` does all this: the READMEs are written in plain TeX, and a slash whose divisor is not clear stops the build.
- ✓ `menu-whole` On a computer a menu shows all it has, without a scroll bar of its own; if the window is low, the page scrolls.
- ✓ `icon-centre` A picture inside a button is in its middle, at rest and when the button is pointed at.

## Motion

- Things travel; they do not appear. A triangle is woven by a thread: its loose end leaves one corner, goes round the second and runs to the third, and it goes back the same way (`Flat.thread`). A line grows from the point it starts at. A point slides along the circle.
- ✓ `no-wait` Nothing waits. A control answers in the next frame. No timers before something is shown.
- ✓ `story-scroll` The scroll chooses the scene of a story, forwards and backwards, and the drawing goes there in one movement. It never starts and turns back: near the border between two scenes small touches change nothing.
- A movement can be interrupted at any moment and continues from where it is.
- ✓ `two-speeds` Two speeds in the style sheet: `--fast` (.16s) for answers, `--move` (.32s) for things that change place.
- ✓ `whole` An object that is turned stays whole, and never jumps: where it would leave its frame it is drawn a little smaller. It keeps clear of the bar above it and of its caption.
- ✓ `rest` At rest nothing is drawn, except the figures of the front door, the threads of the page that does not exist, the circle, the flower of numbers and the wheels under the board, which never stop, and the squares that go up and down in three scenes of the house. The flower waits while one of its numbers is explained. A drawing has one loop, whatever is touched while it draws.
- ✓ `explain` What is explained when the pointer rests on it waits for .075s, so that on the way across a drawing nothing starts.
- ✓ `still-mouse` Only a mouse that moves points at something. The page that scrolls under it does not, and while a drawing changes it answers to nothing: what is pointed at is shown when every part has its place and its colour, and comes back before the next change.
- ✓ `in-place` A page that opens in the middle, after a reload or on the way back, opens as it would be if one had read down to there. Nothing of what is above is played.
- ✓ `no-jumps` What a hand moves goes without jumps: a red point draws the mark little by little, the map stops slowly at the end of the land, and keeps its speed when the hand lets go.
- ✓ `hand-note` A note by hand shows once what a drawing answers to, only to who has a pointer. It writes itself, points, and is gone in eight seconds, or as soon as the drawing is touched. It never covers a word. Who starts the race before has it when the race is over.
- ✓ `one-movement` The page about the board is one movement through eight scenes: every picture follows from one number, so it runs both ways and can turn round at any moment, and where a scene ends the next one begins with the same picture. No object is replaced by another: the board becomes the jaw of a gauge, then a balance, then a board again. No shape is stretched into another either: a new one rolls in, is cut out or is pulled up by its thread. Twice it waits for a hand that swings the thread, and goes on alone if none comes.
- ✓ `past-scenes` Who goes past several scenes sees the last one come in at once, together with the page. Nothing of the others is played, so movements never pile up.
- ✓ `solid` On that page nothing goes through the board or the table, nothing hangs without a thread, and what a hand holds is drawn in front of everything.
- ✓ `wheels-room` The first two scenes of that page change where no words are in sight. Who scrolls faster than the wheels roll takes them along, down and up, so that the drawing is never on the words.
- ✓ `to-spare` On that page gold is what can be cut off and red what cannot. Both are calculated from the shape that is there, never written down, and exactly: a thin piece along a side takes very little, but it takes something.
- ✓ `same-tip` The tip that is ten times sharper is shown ten times larger, and is the same picture. Only the numbers beside it change.
- ✓ `early-button` A button that is pressed while a drawing is on its way does its work when the drawing is there. Pressed in a scene that is not the one on the stage, it brings its own scene first. What a hand begins in one scene ends with it, and what is on its way out cannot be pressed.
- ✓ `calm` With reduced motion, everything is at its place at once.

## Words

- The first screen says which problem it is, who asked it and what happened to it.
- The front door, `index.html`, says that these were open problems and what became of them. Each experience has its own address.
- ✓ `home-link` The name of the site returns to the front door. A separate “Random experience” action on the front door and the experiences list opens an experience at random, never the last one when another is available.
- ✓ `over` No words lie over a drawing, and nothing lies over the bar. On a phone the drawing stays above and the text goes away under it; a phone on its side has them side by side.
- A drawing says what it is. A map has a legend with its colours, the mark carries a small picture of what it stands for, and a limit is something one sees: near it, a hatched strip with its name. Nothing stops for no visible reason.
- On a phone, a drawing that is played with, its result and its button fit on one screen.
- One idea per screen, in words anyone knows. The precise statement comes after, never instead.
- One thing at a time. The first screen of an experience has its source, its name, one short paragraph, one drawing and one main action. Definitions, sliders and tables wait in their own section.
- ✓ `no-scroll-hint` No page tells anybody to scroll, in no experience, not even where the first action is to go on reading. No button goes to the next scene either: one scrolls.
- ✓ `translated` The page can be read through the translator of a browser. A translator answers late, so a sentence that changes is never written again: it goes through `Shell.words`, which writes it once and then changes only its numbers. Numbers, names and formulas are marked `translate="no"`; a formula is marked inside, because Edge takes a marked one out of its sentence. No comma or full stop right after a number where the sentence can do without: Chrome loses it.
- ✓ `filters-line` In the list, every filter is in sight: on the line of the outcomes where they fit, else on a line of their own. Only on a phone (760px or less) they open under a button.
- ✓ `fields` A field always says what the page shows, also after going to another page and coming back.
- The brand links home with a quiet `Beta` indicator beside the site name while the site is in beta; verification scope remains per-result.
- ✓ `shared-links` A link that is shared shows its question and a picture of the page itself, not a poster made for the occasion.
- ✓ `lost-page` An address that does not exist opens a page with the same style, a thread that leads nowhere, and the ways back.

## The front door

The words stand still in the middle, and the figures of the problems float around them. Only here, and on the page that does not exist, do things move for the pleasure of it, so there are rules for that.

- ✓ `front-answer` The first screen says what the site has, in this order: how many questions, that they have answers, how many were proved, refuted and settled in part, and where to go. Each of the three counts leads to its part of the list. All the numbers come from the catalogue. One button is filled, the one that leads to the experiences.
- ✓ `front-figures` Every figure is the object of a problem, the same picture as on its card, without its shadow on the floor. Pointed at, it says the question; pressed, it opens its page. Nothing floats that is not a problem.
- The figures have weight. They drift, push each other away without overlapping, and can be thrown. A hand that is held where there is nothing gathers them, and lets them go with a wave. What a push leaves behind, a spark, a ring or a trail, is a thin line that is gone in less than a second.
- ✓ `front-words` No figure floats over a line of words: it goes round it. Where there is no room there are fewer figures, or none. Only a hand can bring one there, and it leaves as soon as it is let go.
- The circles, the dots and the threads behind the figures are one plane of ink, so faint that nobody reads them as a drawing.
- With less movement every figure stays at its place, and can still be pointed at and opened.
- The page that does not exist is its sister: the same circles and dots, and two threads that a hand can tie.

## The board and its house

- ✓ `one-task` Every screen has one task, and says in which of the five parts of the story it stands. The first button does that task, and a mark says when it is done. Nobody has to solve anything to see the end: one scrolls on.
- ✓ `gold-light` Gold is light and nothing else: a free square, a lit window, the spark between two halves. Which windows are lit is calculated from the pieces, never written down. While all of them are lit it is day; the first dark one brings the dusk: the sun goes down, the shadows grow until everything lies in the shade, and the moon comes up on the other side. The words change colour once, in the middle of it. No shape ever wipes over the page.
- ✓ `no-lines` No line lies over the pieces. A pair is shown by its two squares, which rise, and a spark that goes from one to the other; a rectangle by its four corners, which rise, and its outline flies to its window.
- ✓ `own-board` The board of the reader keeps the rule at every moment. What cannot stay is taken back, and the page says why. No task is found done: the reader starts with an empty board. The page finishes it for who goes on, and takes that back when the scene comes again.
- ✓ `stage-whole` All of it is on the stage in every scene and at every size of the window, also while the camera turns, and what can be pressed is on the screen.
- ✓ `stage-parts` Between two scenes nothing is stretched into something else. The house is a telescope: its floors go into each other and come out again. A board goes down through the ground, and the next one comes up. A small house is a part of the large one: its squares and its windows are lifted out of their real places, stay in the air while the rest goes, and are put down on the other board.
- Its sun casts shadows that are drawn with every picture, because everything on this stage moves.

## The proofs

A proof is shown as a mobile: every theorem hangs by a thread from the ones that it uses, and the smallest hang from Mathlib. `trees.py` reads it from the Lean code.

- ✓ `threads` Every piece is a theorem of the code, and every thread one that Lean finds in it. Nothing is drawn that is not there, and nothing that the result needs is left out.
- ✓ `no-crossing` In the mobile no thread crosses another and no piece touches another. A piece always looks the same, wherever it hangs. Only the eye moves, and from one piece to another it goes in one movement, without a jump.
- ✓ `whole-tree` Where the whole proof is shown, its nails, every piece and the result are on the screen at every size of the window, with room around them, and no piece lies on another. A thread that passes a row has its own lane there: it never goes over a piece. Threads that lead to the same piece join in one trunk, and those that are tied to the bar hang plumb. `layers.js` finds the places.
- ✓ `one-curve` A thread is one curve, without corners. It is the same curve at rest and lit. No thread trembles or swings: not when a hand crosses it, not when one goes to another piece, not when a piece is let go.
- ✓ `tied` The threads are tied to the bar. A hand can pull a piece aside, and the threads lean, but their ends stay where they are.
- ✓ `find-it` Every piece can be found by its name or by a word of its comment, with the key / from anywhere. What is found stays lit in the picture of the whole proof.
- A row of a list says what the piece claims: its comment, or else what Lean has after its name. A ring in place of a dot is a definition.
- ✓ `one-screen` The page of a proof is one screen that does not scroll, at the full width of the window, and nothing on it lies over anything else. It opens at the result. It says the question, the name of the piece and where it is, and no more: the room is for the code and the mobile.
- ✓ `next-back` Next goes through every theorem once, up along a thread as far as Mathlib and then along the next one. Back goes to where the reader was. Both are always there, also as the Left/Right arrow keys outside the proof canvases, and cannot be pressed at the ends. On either canvas, Up/Down follow the dependency path, Left/Right move between siblings, and Home returns to the result. The nails reflect the actual audited axioms of the selected piece; unknown sets are not inferred.
- ✓ `one-strip` What one reads lies on a strip. A list comes from the side where its word is, another file from below or from above, and what was there goes out at the same pace, together with the mark. Nothing jumps or lies over anything else, and a faster hand takes the strip from where it is. The mobile and the whole proof change in the same way.
- ✓ `beside-it` The mobile has the whole Lean file of the chosen piece beside it, scrolled to that piece. The two are one map: what is pointed at in one is marked in the other, and every name in the code leads to what it names. The way back to the result is always at the same place, under the mobile.
- What belongs together says so. In the file, an arrow up marks what holds the piece and one down what hangs from it. In the mobile, a dotted thread joins the places where the same theorem hangs.
- ✓ `stays-put` What opens or closes leaves the reader where they were: long texts scroll in a box of their own, and the button that was pressed stays under the hand.
- ✓ `quiet-threads` The picture of the whole proof takes the place of the mobile, beside the same file and at the same piece. Its threads are faint. Only those from the piece that is pointed at up to Mathlib light up, and never to full white.
- Gold holds several others, blue holds one, and ink hangs straight from Mathlib. The result has the colour of its outcome.
- Only titles are bold.

## Objects in space

- ✓ `picture-first` A problem page opens with a picture of its object. The 3D code is loaded only when somebody reaches for it, its first frame is the same as the picture, and it goes away again on a machine that cannot draw it with ease.
- Only the drawing accepts a turn. Its title and caption remain ordinary selectable text. Arrow keys turn a focused figure without overlaying a badge or outlining the canvas. A device without 3D keeps a named, noninteractive picture.
- ✓ `same-light` The light on an object does not depend on the place on the screen or on whether it moves. No noise, no cheaper light in motion: both flicker.
- ✓ `soft-shadow` The shadow on the floor is computed once and lies on the floor. It is soft, and softer the higher the thing that casts it, without rings or stains. It fades out before the edge of its canvas and of its card, so nothing cuts it. The lamp turns with the pose in which an object rests: in every picture the light comes from the left and the shadow falls to the right. Over an object seen from above the lamp stands higher, so that a tall one keeps its shadow close.
- ✓ `no-clash` Pieces do not go through each other, unless the object is made that way: then `tests/clash.js` says why.
- An object has two readings: turned, it says something else. What is a stair from the side is a table from above. The caption says where to look.
- What would lie one on top of the other gets a floor, a side or a page of its own, or is woven: over, under, over. See-through pieces are no way out.
- Where the problem has a plain figure, the object hides it: `from: 'above'` or `'front'` makes the picture that flat figure, seen from far away, and `yaw` and `pitch` are the pose in which it opens under the pointer. Only when what comes out says something about the problem. The others rest at an angle and show the idea without turning.
- ✓ `opens` A flat object opens when somebody reaches for it and lies flat again when they leave. It takes about a second, without a jump, and nobody who asked for less movement sees it open by itself.
- Two or three colours, each with a meaning. What the caption claims is checked by the code of the object, which stops if it is not so.

## Colour of the drawings

- ✓ `scripts-last` Canvases take their colours from the style sheet, so scripts run after it, at the end of the page and without `defer`: Safari does not wait for it otherwise, and everything is drawn black.
- ✓ `theme-colours` After any change of theme, the colours in use are those of the style sheet.
- Look at every change in Safari and Firefox too, not only in Chrome.
