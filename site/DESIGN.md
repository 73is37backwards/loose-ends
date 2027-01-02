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
- ✓ `aim` What grows under the pointer is what a click takes. The zone that answers and the zone that acts are one, and much larger than the drawing of the point.
- ✓ `word-still` The word of a control never moves. Pointing uses ink and background only, never another colour.
- ✓ `mark-still` The mark of a selector moves only when somebody chooses. When a page opens it is already in its place.
- ✓ `mark-fits` The mark of a selector covers the chosen word exactly, to the fraction of a pixel, also under the pointer.
- In a tray the line rises to 8px under a word that is pointed at and not chosen; only the chosen word is filled.
- ✓ `top-bar` Everything in the top bar is 40px tall and stands on one line: the name, the sections and the theme. The section that is open is filled, like any chosen word.
- A group has one filled button at most: the step we suggest inside the site.
- ✓ `files-line` A paper, a proof and the files are always lines, on every page. On the page of a problem only “Play with it” is filled.

## Colour

- The seven field tints are backgrounds. Blue, gold and red are for the drawings; green means “fits” or “proved”.
- ✓ `full-row` The rows of filters begin and end exactly with the search field above them.
- ✓ `contrast` Text has a contrast of 4.5 or more in both themes.

## Space

- ✓ `grid-4` Margins, padding and gaps are multiples of 4px. Between parts: 8, 16, 24, 40, 72, 128.
- ✓ `in-page` Nothing leaves the page sideways, down to 320px: texts, buttons and fields keep the margin of the page, words stay inside their card and their button. The page hides what sticks out, so its width proves nothing.
- ✓ `card-margin` In the list, a drawing stays 16px or more away from every edge of its card, also when the card is pointed at.
- ✓ `target-size` Everything that can be pressed is 40px tall or more. Exceptions: the points of a drawing (26px), the names in a menu of more than 24 (32px) and “Clear all” and the names in a piece of code, which are words in a line of text.
- ✓ `formula-place` The text of a problem is one column of 45rem: the answer in large letters, the exact statement in grey, then the sections. A formula on its own line starts 24px in, on the left, never in the middle, and is never cut on a computer. Nothing is said twice on a page.
- ✓ `formula-shape` One way to write each thing. A quotient has a bar; the slash stays only in exponents and indices, inside another fraction, between two sets and, in a line of text, inside brackets. The parts of a fraction in a line are four fifths of the text. Roots over letters are equally high whatever the letters are, nothing is left empty after a root, and brackets grow with the fraction between them. `tex.py` does all this: the READMEs are written in plain TeX, and a slash whose divisor is not clear stops the build.
- ✓ `menu-whole` On a computer a menu shows all it has, without a scroll bar of its own; if the window is low, the page scrolls.
- ✓ `icon-centre` A picture inside a button is in its middle, at rest and when the button is pointed at.

## Motion

- Things travel; they do not appear. A line grows from the point it starts at, and goes back the same way.
- Nothing waits. A control answers in the next frame. No timers before something is shown.
- ✓ `on-its-way` Pictures travel before they are needed, and only those of the theme in use. The first ones of a page are asked for with the page; in the list the others follow once it has loaded, the nearest first, a few at a time and after everything else; and those of the other theme that would be on the screen, when a mouse comes near the themes. No picture fades in to hide that it was late. Who saves data, or has a slow line, gets only what is on the screen.
- A movement can be interrupted at any moment and continues from where it is.
- ✓ `two-speeds` Two speeds in the style sheet: `--fast` (.16s) for answers, `--move` (.32s) for things that change place.
- ✓ `whole` An object that is turned stays whole, and never jumps: where it would leave its frame it is drawn a little smaller. It keeps clear of the bar above it and of its caption.
- ✓ `rest` At rest nothing is drawn, except the figures of the front door and the threads of the page that does not exist, which never stop. A drawing has one loop, whatever is touched while it draws. An experience has rules of its own, below.
- Only a mouse that moves points at something. The page that scrolls under it does not (`Flat.moved`).
- ✓ `in-place` A page that opens in the middle, after a reload or on the way back, opens as it would be if one had read down to there. Nothing of what is above is played.
- ✓ `calm` With reduced motion, everything is at its place at once.

## Words

- The first screen of a problem says which problem it is, who asked it and what happened to it. An experience begins with the question alone, and says who asked it, and that it is settled, at its end; the list that leads to it says so before.
- The front door, `index.html`, says that these were open problems and what became of them. Each experience has its own address.
- ✓ `home-link` The name of the site returns to the front door.
- ✓ `over` Nothing lies over the bar, and no words lie over an object: in the list of experiences they stand where the picture is empty. On a phone the drawing stays above and the text goes away under it; a phone on its side has them side by side.
- ✓ `not-read-yet` A page that the machine put together from the repository says so until somebody has read it: “Automatic page, not reviewed yet”, in small quiet words beside the outcome, and “Automatic page” on its card. It is no warning and no badge, and it speaks of the page, not of the proof. The words go when the two lines of the problem lose their draft mark; a page whose lines were written by hand never has them.
- ✓ `left-empty` What nobody has written about a problem is left out or said to be missing, never guessed: a new result without its lines is in the list with its name, its outcome and its exact statement, without a field, a year or names, and no filter offers an empty choice.
- A drawing says what it is. Nothing stops for no visible reason.
- On a phone, a drawing that is played with, its result and its button fit on one screen.
- One idea per screen, in words anyone knows. The precise statement comes after, never instead.
- One thing at a time. Definitions and tables wait in their own section.
- ✓ `no-scroll-hint` No page tells anybody to scroll, in no experience, not even where the first action is to go on reading.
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

## The experiences

- ✓ `stage-own` An experience is a stage of its own: a full window that the hand moves, not a page that scrolls. It brings its own styles, a picture in which nothing moves is drawn again only every second time, and without a graphics card it says so and leads to the problem.
- ✓ `one-core` What experiences share lives in `assets/gpu/` and knows nothing about any of them; what belongs to one lives in its own folder. A visitor fetches one engine only: the one for WebGPU, or the one for WebGL when there is none, when it fails, or when the card has just been lost. Both show the same scenes and obey the same hand.
- ✓ `no-queue` The hand comes before the picture. No picture is asked for while two are still being drawn, so what is on the screen is never old; when they come late the machine is drawn at fewer points, and at more again when there is room.
- Light is real where the card can afford it: what shines shows what is in front of it, a flower lights the brass under it, and a shadow is soft in the measure in which the sun is wide. No surface is perfect: wood has pores, brass has dirt in its corners. What would lie behind the words is left out of the water.
- One object for each problem, and that object is the problem: the disc, its needles and its horns are the colouring, the triangle and the answer. The hand moves the story, not the scroll, and every step asks for one gesture on the object.
- A title, a subtitle and a few quiet links, and nothing behind them: the camera makes room for the words, so they never lie over the object, not even while it is turned.
- Letters and edges are sharp on every screen. A slow graphics card gets fewer points in the picture of the machine, never in the letters.
- ✓ `way-out` The challenge only proposes triangles that have a way out, and none is solved when it arrives. A disc that is almost right is helped the last hair, and whoever comes near is shown the answer: the machine finishes the disc and says so. The glass never says 0 % when it is not: what is too little to be written is `<0.1 %`.
- ✓ `turning` Where the disc can be painted it turns by itself while nobody touches it, stops under the hand that paints, waits a moment for the next stroke, and turns again. There is no button for it.
- ✓ `apart` No flower ever touches another. When two needles come near, their flowers close a little, each inside its own half of the way between them, and open again when they part. They do it from afar and at their own pace, as a flower would, never at once: a needle in a hurry waits for them. And the needles change places without passing through each other.
- ✓ `keys` When the explanation ends the machine is the visitor's, and nothing changes that was not asked for: moving a needle never repaints the disc. A tray slides out of the drum with keys of ivory: where they agree most and least with this disc, the known shapes, a disc that escapes, and a blank one. A key stays down for as long as what it did is there; pressed again, it gives back what the hand had left.
- A new control is a part of the machine: it has a place where it was hidden, comes out as such a thing would, and is made of the same black glass, brass and ivory.
- ✓ `take-away` What the visitor made can be taken away, from the very place where it is made and without leaving it: a picture of the machine as it stands, made by the machine itself, and a link that opens the same record. Nothing is sent anywhere.
- On a phone the machine fills the width and may leave it at the sides, the arrows lie under the thumbs, and the words keep clear of the notch.
- ✓ `signs` A sign shows a gesture on the very thing that the hand has to touch. It goes while the hand is at work, and for good once the gesture has been made, also in the scenes that follow. It comes back only for a moment, to whoever touches where nothing happens or stands still for long before a step that is still to be done.
- No horn hides the number of the glass: it runs along the glass to where it can be read. Lights that explain something and needles that play are never on the record at the same time.
- Between two scenes nothing is stretched, wiped or faded into something else: what changes is something that the machine can do.
- The list shows each experience by one large picture of its object, dark in both themes, with the words on its calm side.
- ✓ `awake` In the list a mouse that comes near wakes the object, in the very place of its picture and with no seam: it does what it can do, as the real one would, and is never only made larger. When the mouse goes, it comes to rest as in the picture and nothing is drawn any more. Who asks for less motion, or has no mouse, gets the picture and fetches nothing else. Who goes in keeps the object before the eyes: the experience goes on from there.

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
- ✓ `proof-figure` A problem that has no object yet shows the figure of its own proof, flat and still, in the same place and at the same size: the result in the middle and every theorem of its Lean code tied to one that uses it, with the colours that the proofs have. No thread crosses another, the caption says what the dots are, and nothing in it offers a turn. It is never an ornament: the code decides every dot. `figure.py` draws it.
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
