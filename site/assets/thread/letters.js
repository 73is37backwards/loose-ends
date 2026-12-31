/* An alphabet for a thread: every letter is one or two lines without thickness, made of straight pieces and arcs. Baseline 0, capitals 1, small letters .64.
   M x y starts, L x y goes straight, A x y r a b goes round a centre from angle a to b in degrees (E x y rx ry a b for an oval), D x y is a dot.
   Accented letters are a letter and a mark. What the hand cannot write (other scripts) is typed very thin off screen and followed along its middle. */
window.Letters = (() => {
  const h = .64, r = .32, G = {
    a: [.64, 'A .32 .32 .32 0 360|M .64 .64 L .64 0'], b: [.64, 'M 0 1 L 0 0|A .32 .32 .32 180 540'], c: [.57, 'A .32 .32 .32 44 316'], d: [.64, 'A .32 .32 .32 0 360|M .64 1 L .64 0'], e: [.64, 'M .005 .33 L .64 .33 A .32 .32 .32 2 318'],
    f: [.36, 'A .32 .80 .19 78 180 L .13 0|M 0 .64 L .33 .64'], g: [.64, 'A .32 .32 .32 0 360|M .64 .64 L .64 -.03 A .33 -.03 .31 0 -148'], h: [.54, 'M 0 1 L 0 0|M 0 .37 A .27 .37 .27 180 0 L .54 0'], i: [.0, 'M 0 .64 L 0 0|D 0 .90'], j: [.12, 'M .12 .64 L .12 -.10 A -.07 -.10 .19 0 -82|D .12 .90'],
    k: [.48, 'M 0 1 L 0 0|M .44 .64 L 0 .23|M .155 .375 L .48 0'], l: [0, 'M 0 1 L 0 0'], m: [.92, 'M 0 .64 L 0 0|M 0 .41 A .23 .41 .23 180 0 L .46 0|M .46 .41 A .69 .41 .23 180 0 L .92 0'], n: [.54, 'M 0 .64 L 0 0|M 0 .37 A .27 .37 .27 180 0 L .54 0'], o: [.64, 'A .32 .32 .32 90 450'],
    p: [.64, 'M 0 .64 L 0 -.32|A .32 .32 .32 180 540'], q: [.64, 'A .32 .32 .32 0 360|M .64 .64 L .64 -.32'], r: [.32, 'M 0 .64 L 0 0|M 0 .37 A .27 .37 .27 180 76'], s: [.40, 'E .205 .482 .185 .158 32 255 L .245 .305 E .195 .158 .205 .158 72 -148'], t: [.36, 'M .13 .92 L .13 .18 A .31 .18 .18 180 282|M 0 .64 L .33 .64'],
    u: [.54, 'M 0 .64 L 0 .27 A .27 .27 .27 180 360 L .54 .64|M .54 .27 L .54 0'], v: [.54, 'M 0 .64 L .27 0 L .54 .64'], w: [.84, 'M 0 .64 L .21 0 L .42 .64 L .63 0 L .84 .64'], x: [.50, 'M 0 .64 L .5 0|M .5 .64 L 0 0'], y: [.54, 'M 0 .64 L .275 .02|M .54 .64 L .135 -.32'], z: [.48, 'M 0 .64 L .47 .64 L 0 0 L .48 0'],
    A: [.80, 'M 0 0 L .40 1 L .80 0|M .13 .325 L .67 .325'], B: [.56, 'M 0 0 L 0 1 L .29 1 A .29 .765 .235 90 -90 L 0 .53|M .29 .53 A .295 .265 .265 90 -90 L 0 0'], C: [.88, 'A .50 .50 .50 42 318'], D: [.78, 'M 0 0 L 0 1 L .28 1 A .28 .50 .50 90 -90 L 0 0'], E: [.52, 'M .52 1 L 0 1 L 0 0 L .52 0|M 0 .53 L .46 .53'], F: [.50, 'M .50 1 L 0 1 L 0 0|M 0 .51 L .44 .51'],
    G: [.96, 'A .50 .50 .50 42 360 L .60 .50'], H: [.70, 'M 0 1 L 0 0|M .70 1 L .70 0|M 0 .52 L .70 .52'], I: [0, 'M 0 1 L 0 0'], L: [.46, 'M 0 1 L 0 0 L .46 0'], M: [.88, 'M 0 0 L .06 1 L .44 .12 L .82 1 L .88 0'], N: [.72, 'M 0 0 L 0 1 L .72 0 L .72 1'], O: [1, 'A .50 .50 .50 90 450'], P: [.55, 'M 0 0 L 0 1 L .28 1 A .28 .73 .27 90 -90 L 0 .46'],
    R: [.58, 'M 0 0 L 0 1 L .28 1 A .28 .73 .27 90 -90 L 0 .46|M .27 .46 L .58 0'], S: [.54, 'E .28 .755 .245 .245 28 255 L .33 .475 E .265 .245 .275 .245 72 -152'], T: [.66, 'M 0 1 L .66 1|M .33 1 L .33 0'], U: [.70, 'M 0 1 L 0 .35 A .35 .35 .35 180 360 L .70 1'], W: [1.16, 'M 0 1 L .28 0 L .58 .92 L .88 0 L 1.16 1'], Y: [.68, 'M 0 1 L .34 .48 L .68 1|M .34 .48 L .34 0'],
    0: [.62, 'E .31 .50 .31 .50 90 450'], 1: [.22, 'M 0 .80 L .22 1 L .22 0'], 2: [.56, 'A .275 .725 .275 168 -38 L 0 0 L .56 0'], 3: [.54, 'A .255 .765 .235 150 -90 A .255 .265 .275 90 -148'], 4: [.62, 'M .46 0 L .46 1 L 0 .27 L .62 .27'], 5: [.55, 'M .50 1 L .13 1 L .07 .56 A .25 .315 .305 126 -145'], 6: [.60, 'M .44 1 L .055 .43|A .30 .295 .295 152 512'], 7: [.52, 'M 0 1 L .52 1 L .15 0'], 9: [.60, 'M .16 0 L .545 .57|A .30 .705 .295 -28 332'],
    '.': [0, 'D 0 .005'], /* the point of a number, with air round it */ '\u2024': [.03, 'M 0 .01 L .03 .01 L .03 .04 L 0 .04 L 0 .01'], ',': [.05, 'M .05 .03 L 0 -.13'], ':': [0, 'D 0 .10|D 0 .56'], '?': [.46, 'A .23 .77 .23 165 -58 L .23 .42 L .23 .27|D .23 .005'], '’': [.05, 'M .06 1.02 L 0 .80'], '/': [.40, 'M 0 -.08 L .40 1.06'], '–': [.42, 'M 0 .36 L .42 .36'],
    J: [.42, 'M .42 1 L .42 .21 A .21 .21 .21 0 -180'], K: [.60, 'M 0 1 L 0 0|M .56 1 L 0 .41|M .175 .594 L .60 0'], Q: [1, 'A .50 .50 .50 90 450|M .63 .31 L .98 -.06'], V: [.74, 'M 0 1 L .37 0 L .74 1'], X: [.66, 'M 0 1 L .66 0|M .66 1 L 0 0'], Z: [.62, 'M 0 1 L .61 1 L 0 0 L .62 0'], 8: [.56, 'E .28 .765 .235 .235 -90 270|E .28 .265 .28 .265 90 450'],
    '%': [.80, 'E .17 .81 .17 .19 90 450|M .68 1 L .12 0|E .63 .19 .17 .19 90 450'], '<': [.44, 'M .44 .62 L 0 .38 L .44 .14'], '+': [.48, 'M 0 .40 L .48 .40|M .24 .64 L .24 .16'], '=': [.46, 'M 0 .50 L .46 .50|M 0 .27 L .46 .27'], '−': [.46, 'M 0 .39 L .46 .39'], '-': [.24, 'M 0 .34 L .24 .34'], '—': [.80, 'M 0 .36 L .80 .36'],
    '(': [.17, 'E .40 .42 .40 .78 125 235'], ')': [.17, 'E -.23 .42 .40 .78 55 -55'], '!': [0, 'M 0 1 L 0 .27|D 0 .005'], ';': [.05, 'D .05 .56|M .05 .03 L 0 -.13'], '…': [.52, 'D 0 .005|D .26 .005|D .52 .005'], '·': [0, 'D 0 .36'],
    '¿': [.46, 'D .23 .635|M .23 .37 L .23 .22 A .23 -.13 .23 122 345'], '¡': [0, 'D 0 .635|M 0 .37 L 0 -.36'],
    '‹': [.17, 'M .17 .54 L 0 .32 L .17 .10'], '›': [.17, 'M 0 .54 L .17 .32 L 0 .10'], '«': [.38, 'M .16 .54 L 0 .32 L .16 .10|M .38 .54 L .22 .32 L .38 .10'], '»': [.38, 'M 0 .54 L .16 .32 L 0 .10|M .22 .54 L .38 .32 L .22 .10'],
    '‘': [.05, 'M 0 1.02 L .06 .80'], '“': [.18, 'M 0 1.02 L .06 .80|M .12 1.02 L .18 .80'], '”': [.18, 'M .06 1.02 L 0 .80|M .18 1.02 L .12 .80'], '‚': [.06, 'M .06 .09 L 0 -.13'], '„': [.18, 'M .06 .09 L 0 -.13|M .18 .09 L .12 -.13'], "'": [0, 'M 0 1.02 L 0 .78'], '"': [.12, 'M 0 1.02 L 0 .78|M .12 1.02 L .12 .78'],
    '&': [.66, 'M .66 0 L .124 .65 A .28 .79 .21 222 -42 L .111 .473 A .26 .26 .26 125 320 L .64 .44'],
    'ß': [.50, 'M 0 0 L 0 .77 A .22 .77 .23 180 -90 L .16 .54 L .22 .54 A .22 .27 .27 90 -90 L .13 0'], 'æ': [1.28, 'A .32 .32 .32 0 360|M .64 .64 L .64 0|M .645 .33 L 1.28 .33 A .96 .32 .32 2 318'], 'œ': [1.28, 'A .32 .32 .32 90 450|M .645 .33 L 1.28 .33 A .96 .32 .32 2 318'],
    'Æ': [.98, 'M 0 0 L .52 1 L .98 1|M .52 1 L .52 0 L .98 0|M .52 .53 L .92 .53|M .17 .325 L .52 .325'], 'Œ': [1.06, 'M .62 1 L .50 1 A .50 .50 .50 90 270 L .62 0 L .62 1 L 1.06 1|M .62 .53 L 1.00 .53|M .62 0 L 1.06 0'],
    'ø': [.64, 'A .32 .32 .32 90 450|M .04 -.05 L .60 .69'], 'Ø': [1, 'A .50 .50 .50 90 450|M .08 -.05 L .92 1.05'], 'ł': [.24, 'M .12 1 L .12 0|M 0 .41 L .24 .59'], 'Ł': [.54, 'M .10 1 L .10 0 L .54 0|M 0 .39 L .32 .60'],
    'đ': [.64, 'A .32 .32 .32 0 360|M .64 1 L .64 0|M .48 .83 L .76 .83'], 'Đ': [.88, 'M .10 0 L .10 1 L .38 1 A .38 .50 .50 90 -90 L .10 0|M 0 .52 L .34 .52'], 'ı': [0, 'M 0 .64 L 0 0'], 'ȷ': [.12, 'M .12 .64 L .12 -.10 A -.07 -.10 .19 0 -82'],
    'ð': [.60, 'A .30 .30 .30 0 360|E 0 .30 .60 .70 0 78|M .15 .76 L .48 .96'], 'þ': [.64, 'M 0 1 L 0 -.32|A .32 .32 .32 180 540'], 'Þ': [.56, 'M 0 1 L 0 0|M 0 .77 L .29 .77 A .29 .50 .27 90 -90 L 0 .23']
  };
  G['Ð'] = G['Đ'];
  /* marks, drawn around x 0 from their foot: the first ones stand above a letter, the last ones hang below it */
  const MARKS = { '\u0301': 'M -.05 0 L .08 .18', '\u0300': 'M .05 0 L -.08 .18', '\u0302': 'M -.12 0 L 0 .14 L .12 0', '\u030c': 'M -.12 .14 L 0 0 L .12 .14', '\u0303': 'A -.069 .04 .08 150 30 A .069 .12 .08 210 330', '\u0308': 'D -.11 .06|D .11 .06', '\u030a': 'E 0 .09 .09 .09 90 450', '\u0306': 'E 0 .14 .12 .13 200 340', '\u0304': 'M -.13 .06 L .13 .06', '\u0307': 'D 0 .09', '\u030b': 'M -.11 0 L -.01 .18|M .05 0 L .15 .18',
    '\u0327': 'M 0 0 L -.01 -.08 A -.02 -.155 .075 86 -130', '\u0328': 'E .02 -.11 .085 .11 90 305', '\u0326': 'M .025 -.11 L -.03 -.29', '\u0323': 'D 0 -.17' }, BELOW = '\u0327\u0328\u0326\u0323';
  /* where the eye finds the middle of a letter, when it is not half its width; and where a cedilla or an ogonek takes hold */
  const MID = { a: .32, b: .32, c: .32, d: .32, p: .32, q: .32, C: .50, G: .50, L: .12, l: 0, r: .19, t: .16, E: .27, F: .25, ß: .25, æ: .96, Æ: .72 }, CEDILLA = { c: .34, C: .52, s: .21, S: .27, t: .24, T: .33, e: .34 }, OGONEK = { a: .63, A: .79, e: .38, E: .46, u: .53, U: .50, o: .32, O: .50 };
  /* how much room each side of a letter asks for: straight sides more, round sides less, open sides least */
  const OPEN = { A: 0, T: 0, W: 0, Y: 0, v: 0, w: 0, x: 0, y: 0, z: 1, k: 1, r: 0, t: 1, f: 0, L: 0, F: 0, P: 1, 7: 0, 4: 1, ',': 0, '.': 1, '\u2024': 4.2, ':': 3.4, '’': 0, s: 1, S: 1, c: 1, e: 1, C: 1, G: 2, K: 1, J: 2, '‘': 0, '“': 0, '”': 0, '‚': 0, '„': 0, "'": 0, '"': 0, '…': 1 }, ROUND = 'abcdeopqsgOCGQSDB0369', side = (k, right) => { const left3 = 'bhklmnpruiBDEFHLMNPRI1', straight = right ? 'adghlmnuqijMNHIU1' : left3 + 'U'; return straight.includes(k) ? .105 : ROUND.includes(k) ? .062 : OPEN[k] !== undefined ? .022 + .02 * OPEN[k] : .06; };
  /* a new sign asks for room like an older one, its left side and its right side */
  const LIKE = { J: ['J', 'I'], K: ['H', 'K'], V: ['Y', 'Y'], X: ['Y', 'Y'], Z: ['z', 'z'], 8: ['0', '0'], '!': ['i', 'i'], '¡': ['i', 'i'], ';': [':', ':'], 'ß': ['B', 'B'], 'æ': ['o', 'e'], 'œ': ['o', 'e'], 'Æ': ['A', 'E'], 'Œ': ['O', 'E'], 'ø': ['o', 'o'], 'Ø': ['O', 'O'], 'ł': ['r', 't'], 'Ł': ['L', 'L'], 'đ': ['d', 't'], 'Đ': ['D', 'D'], 'Ð': ['D', 'D'], 'ı': ['i', 'i'], 'ȷ': ['j', 'j'], 'ð': ['o', 'o'], 'þ': ['b', 'b'], 'Þ': ['B', 'B'] };
  const PAIRS = { To: -.13, Te: -.13, Tr: -.10, Wa: -.05, We: -.05, Wi: 0, Ho: 0, Yo: -.10, ry: .0, ve: -.02, wo: -.02, we: -.02, ow: -.02, ke: -.02, rs: 0, 'r.': -.08, 'y.': -.09, 'e.': 0, ff: -.03, ty: -.01, 'ly': 0, 'r,': -.08, 'no': 0, 'n’': 0, '’t': 0, Ta: -.11, Va: -.07, Ve: -.07, Vo: -.07 };
  const D = Math.PI / 180, draw = path => path.split('|').map(s => { const t = s.split(' '), P = []; for (let i = 0; i < t.length;) { const c = t[i++], n = () => +t[i++]; if (c === 'M') P.push([n(), n()]); else if (c === 'L') { const a = P[P.length - 1], x = n(), y = n(), q = Math.hypot(x - a[0], y - a[1]), m = Math.max(1, Math.ceil(q / .16)); for (let j = 1; j <= m; j++) P.push([a[0] + (x - a[0]) * j / m, a[1] + (y - a[1]) * j / m]); } else if (c === 'D') { const x = n(), y = n(); for (let j = 0; j <= 6; j++) P.push([x + .013 * Math.cos(j * 1.0472), y + .013 * Math.sin(j * 1.0472)]); } else { const x = n(), y = n(), rx = n(), ry = c === 'E' ? n() : rx, a = n(), b = n(), m = Math.max(3, Math.ceil(Math.abs(b - a) / 11 * Math.max(.6, Math.sqrt(rx / .3)))); for (let j = 0; j <= m; j++) { const e = (a + (b - a) * j / m) * D, q = [x + rx * Math.cos(e), y + ry * Math.sin(e)], l = P[P.length - 1]; if (!l || Math.hypot(l[0] - q[0], l[1] - q[1]) > .004) P.push(q); } } } return P; });
  const shift = (L, x, y) => L.map(P => P.map(p => [p[0] + x, p[1] + y])), like = (k, right) => (LIKE[k] || [k, k])[right ? 1 : 0];
  /* a letter as strokes, with its width and the two letters whose sides it has; null if the hand does not know it */
  const made = new Map(), build = k => {
    if (Object.hasOwn(G, k)) return { w: G[k][0], L: draw(G[k][1]), a: like(k, false), b: like(k, true) };
    const [first, ...marks] = k.normalize('NFD'); if (!marks.length || !Object.hasOwn(G, first) || !marks.every(m => Object.hasOwn(MARKS, m))) return null;
    const above = marks.some(m => !BELOW.includes(m)), base = above && first === 'i' ? 'ı' : above && first === 'j' ? 'ȷ' : first, g = glyph(base), tall = /[A-ZÆØbdfhklßþ]/.test(first), mid = MID[first] ?? g.w / 2, out = { w: g.w, L: g.L.slice(), a: g.a, b: g.b };
    let y = tall ? 1.10 : .76;
    for (const m of marks) {
      /* before and after a tall stem the caron is written as an apostrophe; under g the cedilla goes over it, turned */
      if (m === '\u030c' && 'dtlL'.includes(first)) { const x = { d: .73, t: .29, l: .08, L: .20 }[first]; out.L.push(...draw(`M ${x + .05} 1.02 L ${x} .80`)); out.w = Math.max(out.w, x + .05); }
      else if (m === '\u0327' && first === 'g') { out.L.push(...shift(draw('M -.02 0 L .04 .18'), mid, y)); }
      else if (BELOW.includes(m)) out.L.push(...shift(draw(MARKS[m]), (m === '\u0327' ? CEDILLA[first] : m === '\u0328' ? OGONEK[first] : undefined) ?? (first === 'i' || first === 'I' ? 0 : mid), 0));
      else { out.L.push(...shift(draw(MARKS[m]), first === 'i' || first === 'I' ? 0 : mid, y)); y += .22; }
    }
    return out;
  };
  function glyph(k) { let g = made.get(k); if (g === undefined) made.set(k, g = build(k)); return g; }
  /* spaces that a line may break at, those it may not, and signs that take no room */
  const BLANK = /^\s$/, THIN = /^[\u2009\u202f]$/, VOID = /^[\u00ad\u200b-\u200f\u2060\ufeff]$/, HYPHEN = /[\u2010\u2011]/g, clean = s => String(s).normalize('NFC').replace(HYPHEN, '-');
  const hand = s => [...clean(s)].every(k => BLANK.test(k) || VOID.test(k) || !!glyph(k));
  function write(s) { let x = 0, last = null; const out = []; for (const k of s) { if (VOID.test(k)) continue; if (BLANK.test(k)) { x += THIN.test(k) ? .18 : .40; last = null; continue; } const g = glyph(k) || { w: .28, L: [], a: k, b: k }; if (last) x += side(last.b, true) + side(g.a, false) + (PAIRS[last.k + k] ?? PAIRS[last.b + g.a] ?? 0); for (const P of g.L) out.push(P.map(p => [p[0] + x, p[1]])); x += g.w; last = { k, b: g.b, a: g.a }; } return { w: x, L: out }; }

  /* the other scripts. The browser shapes and orders the whole line, so the whole line is typed, not letter by letter */
  const SIZE = 96, FACES = 'system-ui, -apple-system, "PingFang SC", "Hiragino Sans", "Apple SD Gothic Neo", "Geeza Pro", "Kohinoor Devanagari", sans-serif', KANA = /[\u3040-\u30ff]/, WIDE = /[\u2e80-\u9fff\uac00-\ud7af\uf900-\ufaff\uff00-\uff60]/, RTL = /[\u0590-\u08ff\ufb1d-\ufdff\ufe70-\ufefc]/;
  let pen;
  const canvas = () => { if (pen === undefined) pen = typeof document === 'undefined' ? null : document.createElement('canvas').getContext('2d', { willReadFrequently: true }); return pen; };
  const face = (c, s) => { c.font = `100 ${SIZE}px ${KANA.test(s) ? '"Hiragino Sans", ' : ''}${FACES}`; c.direction = RTL.test(s) ? 'rtl' : 'ltr'; c.textAlign = 'left'; c.textBaseline = 'alphabetic'; };
  /* pixels to a capital. Ideograms fill their whole square, so they are written a little smaller */
  const unit = s => SIZE * (WIDE.test(s) ? .80 : .705);

  /* Zhang and Suen: peel the ink, side by side, until a line one pixel wide is left */
  function thin(a, W) {
    let ink = []; for (let p = 0; p < a.length; p++) if (a[p]) ink.push(p);
    for (let more = true; more;) {
      more = false;
      for (let pass = 0; pass < 2; pass++) {
        const off = [];
        for (const p of ink) {
          const n = a[p - W], ne = a[p - W + 1], e = a[p + 1], se = a[p + W + 1], s = a[p + W], sw = a[p + W - 1], w = a[p - 1], nw = a[p - W - 1], B = n + ne + e + se + s + sw + w + nw;
          if (B < 2 || B > 6 || (!n && ne) + (!ne && e) + (!e && se) + (!se && s) + (!s && sw) + (!sw && w) + (!w && nw) + (!nw && n) !== 1) continue;
          if (pass ? !(n && e && w) && !(n && s && w) : !(n && e && s) && !(e && s && w)) off.push(p);
        }
        if (off.length) { more = true; for (const p of off) a[p] = 0; ink = ink.filter(p => a[p]); }
      }
    }
    return ink;
  }
  /* the line of pixels as a graph: ends and crossings are its nodes, the runs between them its edges */
  function graph(a, W, ink) {
    const near = p => { const N = []; for (const d of [-W, 1, W, -1]) if (a[p + d]) N.push(p + d); for (const [v, h] of [[-W, 1], [W, 1], [W, -1], [-W, -1]]) if (a[p + v + h] && !a[p + v] && !a[p + h]) N.push(p + v + h); return N; };
    const N = new Map(ink.map(p => [p, near(p)])), node = new Map(), nodes = [], edges = [], seen = new Set(), at = p => [p % W, Math.floor(p / W)];
    for (const p of ink) {
      if (node.has(p) || N.get(p).length === 2) continue;
      const cross = N.get(p).length > 2, all = [p]; node.set(p, nodes.length);
      for (let i = 0; cross && i < all.length; i++) for (const q of N.get(all[i])) if (!node.has(q) && N.get(q).length > 2) { node.set(q, nodes.length); all.push(q); }
      const c = all.map(at).reduce((s, q) => [s[0] + q[0] / all.length, s[1] + q[1] / all.length], [0, 0]); nodes.push({ p: c, px: all, ends: [] });
    }
    const walk = (from, q, a0) => { const P = [nodes[a0].p]; let last = from; while (!node.has(q)) { seen.add(q); P.push(at(q)); const n = N.get(q), next = n[0] === last ? n[1] : n[0]; last = q; q = next; } const b = node.get(q); P.push(nodes[b].p); edges.push({ a: a0, b, P }); };
    const direct = new Set();
    nodes.forEach((v, i) => { for (const p of v.px) for (const q of N.get(p)) { const j = node.get(q); if (j === undefined) { if (!seen.has(q)) walk(p, q, i); } else if (j > i && !direct.has(i + ' ' + j)) { direct.add(i + ' ' + j); edges.push({ a: i, b: j, P: [v.p, nodes[j].p] }); } } });
    /* rings without any node */
    for (const p of ink) { if (seen.has(p) || node.has(p)) continue; const i = nodes.length; node.set(p, i); nodes.push({ p: at(p), px: [p], ends: [] }); walk(p, N.get(p)[0], i); }
    return { nodes, edges };
  }
  const span = P => P.reduce((s, p, i) => i ? s + Math.hypot(p[0] - P[i - 1][0], p[1] - P[i - 1][1]) : 0, 0);
  /* cut the short hairs, then go on through every crossing along the straightest way, so the thread makes long strokes */
  function strokes({ nodes, edges }, hair) {
    const deg = nodes.map(() => 0); for (const e of edges) { deg[e.a]++; deg[e.b]++; }
    const cut = edges.map(e => { const l = span(e.P); return l < hair && (e.a === e.b && deg[e.a] > 2 || deg[e.a] === 1 && deg[e.b] > 2 || deg[e.b] === 1 && deg[e.a] > 2); });
    const E = edges.filter((e, i) => !cut[i]), link = E.map(() => [null, null]);
    E.forEach((e, i) => { for (const end of [0, 1]) { const P = end ? e.P.slice().reverse() : e.P; let q = P[P.length - 1]; for (let j = 1, l = 0; j < P.length; j++) { l += Math.hypot(P[j][0] - P[j - 1][0], P[j][1] - P[j - 1][1]); if (l >= 6) { q = P[j]; break; } } const d = Math.hypot(q[0] - P[0][0], q[1] - P[0][1]) || 1; nodes[end ? e.b : e.a].ends.push({ i, end, v: [(q[0] - P[0][0]) / d, (q[1] - P[0][1]) / d] }); } });
    for (const n of nodes) {
      const pairs = []; n.ends.forEach((x, i) => n.ends.slice(i + 1).forEach(y => pairs.push([x.v[0] * y.v[0] + x.v[1] * y.v[1], x, y])));
      for (const [dot, x, y] of pairs.sort((p, q) => p[0] - q[0])) if ((dot < -.3 || n.ends.length === 2) && !link[x.i][x.end] && !link[y.i][y.end]) { link[x.i][x.end] = y; link[y.i][y.end] = x; }
    }
    const used = E.map(() => false), out = [], follow = (i, end) => { const P = []; while (i !== undefined && !used[i]) { used[i] = true; const Q = end ? E[i].P.slice().reverse() : E[i].P; P.push(...(P.length ? Q.slice(1) : Q)); const n = link[i][1 - end]; i = n?.i; end = n?.end; } out.push(P); };
    E.forEach((e, i) => { for (const end of [0, 1]) if (!used[i] && !link[i][end]) follow(i, end); });
    E.forEach((e, i) => { if (!used[i]) follow(i, 0); });
    return out;
  }
  /* two passes of averaging take the stairs out; then only the points that bend the line are kept */
  function smooth(P) {
    const n = P.length, ring = n > 3 && Math.hypot(P[0][0] - P[n - 1][0], P[0][1] - P[n - 1][1]) < 1.5;
    for (let pass = 0; pass < 2; pass++) { const Q = P; P = Q.map((p, i) => { if (!ring && (!i || i === n - 1)) return p; const a = Q[i ? i - 1 : n - 2], b = Q[i < n - 1 ? i + 1 : 1]; return [(a[0] + 2 * p[0] + b[0]) / 4, (a[1] + 2 * p[1] + b[1]) / 4]; }); }
    const keep = new Set([0, n - 1]), todo = [[0, n - 1]];
    while (todo.length) { const [i, j] = todo.pop(), a = P[i], b = P[j], dx = b[0] - a[0], dy = b[1] - a[1], l = Math.hypot(dx, dy); let far = .7, k = 0; for (let m = i + 1; m < j; m++) { const d = l > 1 ? Math.abs((P[m][0] - a[0]) * dy - (P[m][1] - a[1]) * dx) / l : Math.hypot(P[m][0] - a[0], P[m][1] - a[1]); if (d > far) { far = d; k = m; } } if (k) { keep.add(k); todo.push([i, k], [k, j]); } }
    return [...keep].sort((a, b) => a - b).map(i => P[i]);
  }
  const traced = new Map();
  function trace(s) {
    let done = traced.get(s); if (done) return done;
    const c = canvas(); face(c, s);
    const m = c.measureText(s), pad = 4, left = Math.ceil(m.actualBoundingBoxLeft) + pad, up = Math.ceil(m.actualBoundingBoxAscent) + pad, W = left + Math.ceil(Math.max(m.width, m.actualBoundingBoxRight)) + pad, H = up + Math.ceil(m.actualBoundingBoxDescent) + pad, u = unit(s);
    c.canvas.width = W; c.canvas.height = H; face(c, s); c.fillStyle = c.strokeStyle = '#000'; c.lineWidth = 1.1; c.lineJoin = 'round'; c.fillText(s, left, up); c.strokeText(s, left, up);
    const px = c.getImageData(0, 0, W, H).data, a = new Uint8Array(W * H);
    for (let y = 1; y < H - 1; y++) for (let x = 1; x < W - 1; x++) if (px[(y * W + x) * 4 + 3] > 100) a[y * W + x] = 1;
    const solid = a.slice(), ink = thin(a, W), lines = strokes(graph(a, W, ink), .085 * u).filter(P => P.length > 1).map(smooth);
    /* a small round dot can be peeled away to nothing: put back one where ink was left without a line */
    const mark = p => { const all = [p]; let kept = false; solid[p] = 0; for (let i = 0; i < all.length; i++) { const q = all[i]; kept ||= !!a[q]; for (const d of [-W - 1, -W, -W + 1, -1, 1, W - 1, W, W + 1]) if (solid[q + d]) { solid[q + d] = 0; all.push(q + d); } } return kept && all.length > 1 ? null : all; };
    const dots = []; for (let p = 0; p < solid.length; p++) if (solid[p]) { const all = mark(p); if (all && all.length > 2) dots.push([all.reduce((t, q) => t + q % W, 0) / all.length, all.reduce((t, q) => t + Math.floor(q / W), 0) / all.length]); }
    /* in the order it is read, each stroke from its first end */
    const way = RTL.test(s) ? -1 : 1, rank = p => way * p[0] + .35 * p[1];
    const L = lines.map(P => rank(P[P.length - 1]) < rank(P[0]) ? P.reverse() : P);
    for (const [x, y] of dots) L.push(Array.from({ length: 7 }, (_, j) => [x + .013 * u * Math.cos(j * 1.0472), y + .013 * u * Math.sin(j * 1.0472)]));
    const start = P => Math.min(...P.map(p => way * p[0])); L.sort((p, q) => start(p) - start(q));
    /* to the units of the hand, with no straight piece longer than in it */
    done = { w: m.width / u, L: L.map(P => { const Q = []; P.forEach((p, i) => { const q = [(p[0] - left) / u, (up - p[1]) / u]; if (i) { const b = Q[Q.length - 1], k = Math.ceil(Math.hypot(q[0] - b[0], q[1] - b[1]) / .16); for (let j = 1; j < k; j++) Q.push([b[0] + (q[0] - b[0]) * j / k, b[1] + (q[1] - b[1]) * j / k]); } Q.push(q); }); return Q; }) };
    if (traced.size > 200) traced.delete(traced.keys().next().value);
    traced.set(s, done); return done;
  }
  /* a line of words as strokes, with its width. The unit is the height of a capital */
  function set(s) { s = clean(s); return hand(s) || !canvas() ? write(s) : trace(s.trim()); }
  /* the width alone, which needs no tracing */
  function width(s) { if (hand(s) || !canvas()) return write(s).w; const c = canvas(); face(c, s); return c.measureText(s).width / unit(s); }

  /* where a line may break: at spaces, and between ideograms and kana, but never before a closing sign or after an opening one */
  const LOOSE = /[\u3040-\u30ff\u31f0-\u31ff\u3400-\u9fff\uf900-\ufaff\uff00-\uff60\u3000-\u303f]|[\ud840-\ud87f][\udc00-\udfff]/, CLOSING = /^[、。，．！？：；）」』】》〉〕｝…‥・ー々ぁぃぅぇぉっゃゅょゎァィゥェォッャュョヮヵヶ,.!?:;)\]}”’»]/, OPENING = /[（「『【《〈〔｛(\[{“‘«]$/, UNSPACED = /[\u0e00-\u0eff\u1000-\u109f\u1780-\u17ff]/;
  function pieces(s) {
    const out = [];
    for (const word of s.split(/[^\S\u00a0\u202f\ufeff]+/)) {
      if (!word) continue;
      const parts = UNSPACED.test(word) && typeof Intl !== 'undefined' && Intl.Segmenter ? [...new Intl.Segmenter(undefined, { granularity: 'word' }).segment(word)].map(x => x.segment) : word.match(new RegExp(`${LOOSE.source}|(?:(?!${LOOSE.source})[^])+`, 'g'));
      const joined = []; for (const p of parts) { const n = joined.length; if (n && (CLOSING.test(p) || OPENING.test(joined[n - 1]))) joined[n - 1] += p; else joined.push(p); }
      joined.forEach((t, i) => out.push({ t, gap: i || !out.length ? '' : ' ' }));
    }
    return out;
  }
  /* words in as few lines as fit, as even as they can be, and never one short word alone */
  function wrap(s, most) {
    const W = pieces(clean(s)), n = W.length, best = []; if (!n) return [''];
    best[n] = { count: 0, cost: 0 };
    for (let i = n - 1; i >= 0; i--) {
      let line = '';
      for (let j = i; j < n; j++) {
        line += (j > i ? W[j].gap : '') + W[j].t; const w = width(line); if (w > most && j > i) break;
        const gap = 1 - w / most, stop = /[.,:?!;…、。，！？]$/.test(W[j].t) && j < n - 1, count = 1 + best[j + 1].count, cost = best[j + 1].cost + gap * gap + (w < most * .3 ? .6 : 0) - (stop ? .25 : 0);
        if (!best[i] || count < best[i].count || count === best[i].count && cost < best[i].cost) best[i] = { count, cost, line, next: j + 1 };
      }
    }
    const L = []; for (let i = 0; i < n; i = best[i].next) L.push(best[i].line); return L;
  }
  return { set, wrap, hand, has: k => !!glyph(k) };
})();
