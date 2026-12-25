# Visual contract

The rules every page follows. `node site/tests/design.mjs` checks the ones marked ✓ in Chrome and in the style sheet. A change that breaks a rule is a mistake, or it changes this file first.

## Idea

The site is made of **points, lines and flat paper**, like the mathematics in it. Nothing shines, floats or glows. Colour is a plane, never a gradient.

## Shapes

- ✓ Two shapes only: straight corners and circles. No rounded rectangles.
- ✓ No shadows, except under a menu that is open over the page.
- ✓ A control is **a word on a line**. The line is 3px of ink. Pointing at the control turns it over: a line rises and fills the word, a filled button drains into its line. What is chosen stays filled.
- The search reads the whole text of every problem, forgives slips of the pen, and puts the best match first. ✓ A card that is there for something it does not show says what, in the place of its year and names, and the words that were found are marked.
- ✓ Any drawing with many see-through shapes goes to the graphics card in one order. Safari paints them too slowly one by one.
- ✓ What grows under the pointer is what a click takes. The zone that answers and the zone that acts are one, and much larger than the drawing of the point.
- ✓ **The word of a control never moves.** Pointing uses ink and background only, never another colour.
- ✓ The mark of a selector moves only when somebody chooses. When a page opens it is already in its place.
- In a tray the line rises to 8px under the word that is pointed at; only the chosen word is filled.
- ✓ Everything in the top bar is 40px tall and stands on one line: the name, the sections and the theme. The section that is open is filled, like any chosen word.
- One filled button per group: the step we suggest. The rest are lines.

## Colour

- The seven field tints are backgrounds. Blue, gold and red are for the drawings; green means “fits” or “proved”.
- ✓ Text has a contrast of 4.5 or more in both themes.

## Space

- ✓ Margins, padding and gaps are multiples of 4px. Between parts: 8, 16, 24, 40, 72, 128.
- ✓ Text never covers a drawing, not even with the empty part of its box, at any window size.
- ✓ In the list, a drawing stays 16px or more away from every edge of its card, also when the card is pointed at.
- ✓ A number in a circle is in the middle by its ink, not by the box of its letters. Every canvas uses `Flat.label` for that.
- A chart keeps a margin wide enough for its marker, and every line has its name at its end. Dotted lines are made of round points at equal distances along the curve.
- ✓ A number beside a point keeps the same gap when the point grows.
- ✓ Everything that can be pressed is 40px tall or more (points of a drawing: 26px).

## Motion

- **Things travel; they do not appear.** A triangle opens from one of its corners and closes into it. A line grows from the point it starts at. A point slides along the circle.
- ✓ **Nothing waits.** A control answers in the next frame. No timers before something is shown.
- ✓ The scroll chooses the scene of a story, forwards and backwards, and the drawing goes there in one movement. It never starts and turns back: near the border between two scenes small touches change nothing.
- A movement can be interrupted at any moment and continues from where it is.
- ✓ Two speeds in the style sheet: `--fast` (.16s) for answers, `--move` (.32s) for things that change place.
- ✓ At rest nothing is drawn, except the circle that turns.
- ✓ With reduced motion, everything is at its place at once.

## Words

- The first screen says which problem it is, who asked it and what happened to it.
- The front door, `index.html`, opens an experience at random, never the same twice in a row. Each experience has an address of its own.
- The name of the site does the same, and never opens the one already open. ✓ A quiet note to its right says so, with a thin arrow, once per visit, and leaves by itself in less than five seconds. It fades in and out, and nothing else moves.
- On a phone, a drawing that is played with, its result and its button fit on one screen.
- One idea per screen, in words anyone knows. The precise statement comes after, never instead.
- **One thing at a time.** The first screen of an experience has its source, its name, one short paragraph, one drawing and one main action. Definitions, sliders and tables wait in their own section. The list shows the search and the outcome; the other filters open when somebody asks for them.
- While the site is a beta, the word stands under its name, small and pale.

## Objects in space

- ✓ A problem page opens with a picture of its object. The 3D code is loaded only when somebody reaches for it, its first frame is the same as the picture, and it goes away again on a machine that cannot draw it with ease.
- ✓ The light on an object does not depend on the place on the screen or on whether it moves. No noise, no cheaper light in motion: both flicker.
- The shadow on the floor is computed once and lies on the floor. It is soft, and softer the higher the thing that casts it.
- Pieces do not go through each other, unless the object is made that way.
- Problems that are flat are seen from above and hardly turn.

## Colour of the drawings

- ✓ Canvases take their colours from the style sheet, so scripts run after it, at the end of the page and without `defer`: Safari does not wait for it otherwise, and everything is drawn black.
- ✓ After any change of theme, the colours in use are those of the style sheet.
- Look at every change in Safari and Firefox too, not only in Chrome.
