/* Room for one more: the story. Each scene says what it wants from the stage when it comes, what a hand can do in it, and what its reader is asked to do. The
   filled button does the task of the scene. The way on is the page itself: it is read downwards, like any other */
(function () {
  'use strict';
  const { clamp, swing } = Flat, { EMPTY, DOT, Moves, Search, count, twenty, known, turned, PAPER, SIXTEEN } = Light, { now, H, WIN, IDS, N, ALL, FULLY, RISE, TOP, V, aim, have, want, lift, fall, sea, gold, dim, mark, flap, open, wait, lean, awake, frame, hand, rope, air, gust, GUST, cursor, half, rowsOf, windowOf, dist, around, place, high, look, litOn, total, shine, lay, drop, stir, stirAll, flash, raise, frameAt, unframe, corners, offer, release, cheer, link, squareAt, windowAt, lens, wake } = View, { calm, words } = Shell, $ = s => document.querySelector(s);
  const steps = [...document.querySelectorAll('.house .step')], [COVER, ONE, EVERY, DOTS, TWENTY, PAIR, BUILD, LIGHT, MORE, CROSS, SIXT, MOVE, TIE, FOUR, END] = steps.keys(), LAST = END, none = m => Array(4 * m).fill(EMPTY);
  let goal = 0, stage = null, tug = null, film = null, plans = [], seen = new Set(); const live = () => calm.matches || now.settle;

  /* ---- where each scene is seen from ---- */
  const FRONT = { side: -.44, high: .46, fold: Math.PI / 2, tall: .8 }, ABOVE = { side: 0, high: 1.08, fold: .5, tall: .56, above: true }, LOW = { side: -.62, high: .42, fold: Math.PI / 2, tall: .46 }, HUT = { side: -.5, high: .62, fold: Math.PI / 2, tall: 1.02, rows: 2, cols: 2, room: .72 };
  const VIEW = { [COVER]: FRONT, [ONE]: HUT, [EVERY]: { ...FRONT, side: -.26, high: .56 }, [DOTS]: ABOVE, [TWENTY]: ABOVE, [PAIR]: { ...HUT, side: -.42, high: .72, cols: 3, room: .78 }, [BUILD]: ABOVE, [LIGHT]: { ...FRONT, side: -.2, high: .74, fold: 1.42 }, [MORE]: FRONT, [CROSS]: { ...HUT, side: .42, high: .8 }, [SIXT]: { ...FRONT, side: .36, high: .46, rows: 16 }, [MOVE]: { ...LOW, rows: 16 }, [TIE]: { ...LOW, rows: 16 }, [FOUR]: { ...LOW, side: .62 }, [END]: ABOVE };

  /* A small house is a part of the large one. Which: for the first, the rectangle that the next scene begins with; for a pair, two rows of the reader's board with the dots of that scene; and for light
     without a lamp, the two pairs that cross on the board of 16 rows, where its light begins. On another board, two rows where two pairs cross, if there are any */
  const four = (i, j, a, b) => ({ 0: 4 * i + a, 1: 4 * i + b, 4: 4 * j + a, 5: 4 * j + b });
  function partOf(was, k) {
    const s = VIEW[k].rows === 2 ? k : VIEW[was].rows === 2 ? was : -1, o = s === k ? was : k; if (s < 0 || VIEW[o].rows === 2) return null; if (s === ONE) return four(3, 8, 0, 2);
    const who = VIEW[o].rows === 16 ? SIXTEEN : s === k ? have : mine, R = [...Array(14).keys()], is = (i, a) => who[4 * i + a] === DOT; if (s === PAIR) { const [i, j] = R.flatMap(i => R.map(j => [i, j])).find(([i, j]) => i < j && !is(i, 0) && !is(i, 1) && is(i, 2) && !is(j, 0) && is(j, 1) && is(j, 2)) || [4, 9]; return Object.fromEntries([0, 1, 2].flatMap(a => [[a, 4 * i + a], [4 + a, 4 * j + a]])); }
    if (who === SIXTEEN) return four(6, 7, 0, 3); for (const i of R) for (let j = i + 1; j < 14; j++) for (const [a, b] of Light.TWO) if (who[4 * i + a] === 4 * j + b && who[4 * i + b] === 4 * j + a) return four(i, j, a, b); return four(5, 8, 0, 3);
  }

  /* ---- words and tasks ---- */
  const say = (e, text, ...v) => words(e, text, ...v), box = k => steps[k].querySelector('.say'), tell = (text, ...v) => say(box(goal), text, ...v), TASK = steps.map(e => [...e.querySelectorAll('.task')]), MAIN = steps.map(e => e.querySelector('.main')), did = new Set();
  /* a task that is done gets its mark; stateful goals uncheck cleanly if undone or cleared */
  function done(k = goal, n = 0) { const e = TASK[k][n]; if (!e || did.has(e)) return; did.add(e); e.classList.add('ok'); if (TASK[k].every(t => did.has(t))) MAIN[k].classList.add('line'); }
  function undone(k = goal, n = 0) { const e = TASK[k][n]; if (!e || !did.has(e)) return; did.delete(e); e.classList.remove('ok'); }

  /* ---- time: a film runs by itself once and can then be moved by hand, and plans are for later. Both end with their scene. asked: somebody wants to see it, also with less movement ---- */
  const play = (from, to, pace, at, asked = false) => { film = calm.matches && !asked ? null : { t: from, to, pace, at, n: null }; at(film ? from : to); wake(); }, stop = () => { film = null; };
  const later = (t, f) => { plans.push({ t, f }); wake(); };
  now.step = dt => { let busy = waves(dt); if (film) { const f = film; f.t = Math.min(f.to, f.t + dt * f.pace); const n = Math.floor(f.t + 1e-6); if (n !== f.n) { f.n = n; f.at(n); } if (film === f && f.t >= f.to) film = null; busy = true; } if (plans.length) { const due = []; for (const p of plans) if ((p.t -= dt) <= 0) due.push(p); if (due.length) { plans = plans.filter(p => p.t > 0); for (const p of due) p.f(); } busy = true; } return busy; };

  /* ---- what the reader has: first dots, and then a board. What the page adds for who goes on without finishing is taken back when that scene comes again, so nobody finds a task that is done already ---- */
  const H14 = H[14], bare = who => who.map(v => v === DOT ? DOT : EMPTY), lamps = who => who.flatMap((v, c) => v === EMPTY ? [c] : []), heads = who => who.flatMap((v, c) => v > c ? [c] : []);
  let dots = none(14), newer = true, mine = none(14), own = null, past = []; const keep = who => { mine = who; own = null; ask(); }, mark20 = who => { dots = who; newer = true; };
  /* a helper looks for a way to 37 from every board, on its own thread */
  let helper = null, asked = 0, way = null, far = 0, sure = false, reachable = 37, owed = false; const leads = who => way && who.every((v, c) => v === EMPTY || way[c] === v) && way.every((v, c) => v !== DOT || who[c] === DOT); try { helper = new Worker($('script[src*="windows-core"]').src); helper.onmessage = ({ data }) => { if (data.id !== asked) return; if (data.kind === 'reach') far = Math.max(far, data.pieces); if (data.kind === 'way') way = data.who; if (data.kind === 'end') { far = Math.max(far, data.pieces); sure = true; } if (data.kind === 'none') way = known(mine); score(); if (owed && way) assist(); }; helper.onerror = () => { helper = null; if (owed) assist(); }; } catch { helper = null; }
  function ask() { asked++; owed = false; const n = count(mine); if (n.pieces === 37) way = mine; if (n.dots === 20 && leads(mine)) { far = 37; sure = true; return; } way = null; sure = false; far = n.pieces; if (n.dots < 20) return; if (helper) helper.postMessage({ id: asked, who: mine }); }
  /* who goes on without having finished gets the rest: all the dots first, and then the pairs, with as many of the own ones as possible */
  const ready = () => { if (!newer) return; newer = false; past = []; keep(twenty(dots)); }, finish = () => { ready(); if (count(mine).pieces === 37) return; const was = mine; if (!way && count(mine).pairs) { const q = new Search(H14, mine, mine.flatMap((v, c) => half(v) ? [c] : [])); q.run(40); if (q.most === 37) way = q.best; } keep(way || known(mine)); own = was; };
  const sweep = c => (c >> 2) * .03 + (c & 3) * .025;

  /* ---- light, step by step ---- */
  /* the moment of each window is that of its turn */
  const turnsOf = who => { const m = rowsOf(who), s = H[m].steps(who), at = new Int16Array(ALL).fill(-1); s.when.forEach((t, w) => { at[IDS[m][w]] = t; }); const by = []; s.from.forEach((f, w) => { by[IDS[m][w]] = f; }); return { ...s, at, by, m, who, most: s.counts.length - 1 }; };
  const lightAt = (s, t) => { const L = new Uint8Array(ALL); for (const w of IDS[s.m]) L[w] = s.at[w] >= 0 && s.at[w] <= t ? 1 : 0; return L; };
  /* one step of the light: what is lit by then, which pairs hand it on, and the sparks that go over them now */
  let shown = -9; function step(s, t) { shine(lightAt(s, t), (w, on) => on ? .3 + (w * 7 % 11) * .02 : 0, { m: s.m }); for (const c of heads(s.who)) stir(c, s.woke[c] >= 0 && s.woke[c] < t || t >= 0 && Light.online(c, s.who[c])); if (t > shown) { const used = new Map(); for (const w of IDS[s.m]) if (s.at[w] === t) { const f = s.by[w]; if (f.was !== undefined) used.set(Math.min(f.x, f.y), f.x < f.y ? 1 : -1); else if (f.cross) used.set(Math.min(...f.cross), 1); } for (const [c, d] of used) d > 0 ? flash(c, s.who[c]) : flash(s.who[c], c); } shown = t; if (t < 0) tell('Only the two lamps.'); else tell('Step {0} of {1}: {2} of {3} windows lit.', t + 1, s.most + 1, s.counts[t], IDS[s.m].length); wake(); }
  const calmly = () => { plans = []; unframe(); link(-1); mark.fill(0); lean.fill(0); };
  let S14 = null; const S16 = turnsOf(SIXTEEN), spreadAt = t => step(S14, Math.round(t)), sixteenAt = t => step(S16, Math.round(t));
  /* The way of the light to one window, from the place where it starts: a lamp, two pairs that cross, or a pair in one line. In each step one corner of a lit
     rectangle goes over a pair to its other half. Where that corner and the opposite one are in one line there was no rectangle: then the light came from the own
     window of the pair */
  function follow(s, w) { const L = []; for (let v = w; ;) { const f = s.by[v]; if (f.was === undefined) return { first: v, over: L }; L.unshift({ ...f, to: v }); if (f.was >= 0) v = IDS[s.m][f.was]; else if (Light.online(f.x, f.y)) return { first: -1, over: L }; else v = windowOf(f.x, f.y); } }

  /* ---- the last piece, in the air above the two lamps ---- */
  const FIRST = turned(PAPER, [6, 8], [3, 2]); let whole = FIRST, order = null; const last = () => MAIN[goal];
  const above = (a, b, y = 2.7, size = 1.5) => { air.a = a; air.b = b; air.down = false; air.to = air.rest = y; air.size = size; wake(); };
  function lastPiece(who) { whole = who; order = turnsOf(who); above(...lamps(who)); say(last(), 'Put it in'); tell(''); lay(who, sweep); shine(FULLY); }
  function toggle() {
    if (air.to <= 0 && !air.down) return; if (!air.down) { air.to = 0; air.y.v = 2; return wake(); }
    /* out again: the lamps light their windows, and the light goes back to all the others */
    const { a, b } = air; above(a, b); air.y.x = .02; air.y.v = 0; have[a] = have[b] = want[a] = want[b] = EMPTY; for (const c of heads(whole)) if (!awake[c]) stir(c, 1, .1 + order.woke[c] * .085); shine(FULLY, w => order.at[w] * .085); say(last(), 'Put it in'); tell('');
  }
  function landed() {
    if (air.down) return; const { a, b } = air, w = [...whole]; w[a] = b; w[b] = a; air.down = true; drop(a, b, .001); drop(b, a, .001); for (const c of [a, b]) { lift.v[c] -= 5; for (const d of around(c)) lift.v[d] -= 1.4; }
    const L = litOn(w), n = 546 - total(L), s = turnsOf(w); shine(L, w => order.at[w] * .075 + .05); for (const c of heads(whole)) if (s.woke[c] < 0) stir(c, 0, .25 + order.woke[c] * .075); say(last(), 'Take it out'); MAIN[goal].classList.add('line'); tell('{0} of 546 windows go dark, so it cannot stay.', n);
  }
  now.landed = () => { const S = SCENE[goal]; if (S.landed) S.landed(); };

  /* ---- the board of the reader, pair by pair ---- */
  let pick = null, can = new Set(), looked = false; const UI = { [BUILD]: ['#pieces', '#reach'], [END]: ['#pieces2', '#reach2'] };
  function score() { if (sure || far === 37) reachable = far; const n = count(mine).pieces; for (const k of [BUILD, END]) { const [a, b] = UI[k]; $(a).textContent = n; $(b).textContent = Math.max(reachable, n); } $('#undo').disabled = !past.length; const full = n === 37; $('#help').disabled = full; $('#help2').hidden = full; say($('#rest'), full ? 'Start again' : 'Fill it'); if (full && !own) done(BUILD); else if (!full) undone(BUILD); }
  /* the lamps where no pair can start any more are small */
  function dull() { const L = new Set(H14.open(mine).flat()), full = count(mine).pieces === 37; for (let c = 0; c < 56; c++) dim[c] = pick !== null ? can.has(c) ? 1 : .3 : mine[c] !== EMPTY || L.has(c) || full ? 1 : .3; mark.fill(0); if (pick !== null) for (const c of can) mark[c] = RISE; wake(); return L.size; }
  const DONE = '37 pieces, and every window is lit.', state = () => { const { pieces, pairs } = count(mine); tell(pieces === 37 ? DONE : !H14.open(mine).length ? 'No other pair fits: {0} pieces. Take some back, or ask for help.' : pairs ? 'Choose a gold square for the next one.' : 'Choose a gold square for the first half.', pieces); };
  /* a complete board: the light runs once over the house, from the last pair to every window */
  const party = (c, late = 0) => { cheer(c, late); for (const h of heads(mine)) flash(h, mine[h], late + Math.hypot((h >> 2) - (c >> 2), 1) * GUST); };
  function unpick() { pick = null; rope.from = null; rope.to = null; glance(null); dull(); }
  function choose(c) { owed = false; can = new Set(H14.partners(mine, c)); if (!can.size) { lift.v[c] -= 3; offer(-1); tell('No pair can start here any more: wherever its other half goes, some window goes dark.'); return; } pick = c; const p = place(c), h = release(c); rope.from = c; rope.h = calm.matches ? 0 : h; rope.v = 0; rope.to = null; rope.at.forEach((o, i) => { o.x = p[i] + (i === 1 ? h : 0); o.v = 0; }); dull(); tell('Now its other half. {0} squares are possible.', can.size); }
  /* what the house would look like with the pair that is held */
  function glance(c) {
    if (c === null || pick === null || c === pick || mine[c] !== EMPTY) { rope.bad = false; if (looked) { looked = false; lean.fill(0); shine(FULLY, null, { sky: false }); if (pick !== null) tell('Now its other half. {0} squares are possible.', can.size); } return; }
    /* untested: one dark window alone. In 100,000 tries there were always two or more */
    rope.bad = !can.has(c); loose({ c }); const w = [...mine]; w[pick] = c; w[c] = pick; const L = litOn(w), n = 546 - total(L); looked = n > 0; for (const w of IDS[14]) lean[w] = L[w] ? 0 : .8; shine(L, null, { sky: false }); if (n) tell(n === 1 ? 'Here one window would go dark.' : 'Here {0} windows would go dark.', n); else tell('Here every window stays lit.');
  }
  /* the loose half goes with the hand, and is drawn to the middle of a square */
  const loose = ({ c, x, y }) => { const p = c >= 0 && c !== pick ? place(c) : null, q = x === undefined ? null : lens.floor(x, y, TOP + .3); if (p && mine[c] === EMPTY) rope.to = [q ? q[0] + (p[0] - q[0]) * .7 : p[0], TOP + RISE + .16, q ? q[2] + (p[2] - q[2]) * .7 : p[2]]; else rope.to = q ? [q[0], TOP + .5, q[2]] : null; };
  /* the pair falls, and the windows that lived from its two lamps close for a moment, until the light has found another way */
  function join(a, b, high = .9) { const was = turnsOf(mine), w = [...mine]; w[a] = b; w[b] = a; past = [...past.slice(-79), mine]; keep(w); pick = null; rope.from = rope.to = null; looked = false; lean.fill(0); drop(a, b, .01); drop(b, a, high); const s = turnsOf(w); for (const v of IDS[14]) if (was.at[v] === 0 && s.at[v] > 0) { flap.v[v] -= 17; wait[v] = 0; } flash(a, b, .35); shine(FULLY); const more = dull(), n = count(w).pieces; score(); if (more && n < 37) return tell('It stays, and {0} more would make 37.', 37 - n); state(); if (n === 37) party(a, .5); }
  function back() { if (!past.length) return; const w = past.pop(); unpick(); keep(w); lay(w); dull(); score(); state(); }
  function clear() { unpick(); if (count(mine).pairs) past.push(mine); keep(bare(mine)); lay(mine, sweep); dull(); score(); state(); }
  function assist() {
    unpick(); offer(-1); owed = false; if (count(mine).pieces === 37) return; /* while the helper is still looking the page says so, and helps as soon as there is a way */ if (!way && helper && count(mine).pairs) { owed = true; return tell('One moment: looking for a way.'); } way ||= known(mine); const gone = heads(mine).filter(c => way[c] !== mine[c]), next = heads(way).filter(c => mine[c] !== way[c]);
    if (gone.length) { past.push(mine); const w = [...mine]; for (const c of gone) { w[mine[c]] = EMPTY; w[c] = EMPTY; } keep(w); lay(w); dull(); score(); tell('No way to 37 was found. Pairs that had to go: {0}.', gone.length); return; }
    const c = next[0]; join(c, way[c], 1.1); fall.x[c] = calm.matches ? 0 : 1.1; }
  function rest() { if (count(mine).pieces === 37) return clear(); unpick(); past.push(mine); finish(); own = null; lay(mine, sweep); dull(); score(); tell(DONE); party(0, 1); }

  /* ---- squares that go up and down ---- */
  const M = new Moves(H[16], SIXTEEN), beat = [2, 3], PACE = Array.from({ length: N }, (_, c) => .75 + ((c * 37) % 23) / 23 * .85), WAY = Array.from({ length: N }, (_, c) => (c * 2.39996) % (2 * Math.PI)), free = new Float64Array(N), eased = { x: 0, v: 0 }, within = (v, a, b) => Math.max(a, Math.min(b, v)), DEEP = -.65, HIGH = 1.5, MID = .62, spare1 = new Float64Array(N), spare2 = new Float64Array(N), one = new Float64Array(N); let ties = 0, pins = [], pinned = 0, seaOf = MOVE;
  /* the sea of a scene, and the hand that pulls one square of it */
  function waves(dt) {
    const on = goal === MOVE || goal === TIE || goal === FOUR; let busy = false; if (now.tide !== +on) { now.tide = live() ? +on : on ? Math.min(1, now.tide + dt / 1.2) : Math.max(0, now.tide - dt / .5); busy = true; } if (!now.tide) return busy; now.pulling = !!tug;
    const t = calm.matches ? 2 : now.clock, k = swing(now.tide), rate = tug ? .3 : 1; if (on) seaOf = goal; if (live()) { eased.x = ties; eased.v = 0; } else busy = Flat.glide(eased, goal === TIE ? ties : seaOf === TIE ? eased.x : 0, dt, 9, .002) || busy; for (let c = 0; c < N; c++) free[c] = .4 * Math.sin(PACE[c] * t * 1.5 + WAY[c]) * rate; let base = MID, out = free;
    if (seaOf === FOUR) { base = 0; for (let c = 0; c < N; c++) free[c] = pins[c] < pinned ? 0 : .95 + .22 * Math.sin(PACE[c] * t * 1.5 + WAY[c]) * rate; if (tug) { tug.stuck = pins[tug.c] < pinned; free[tug.c] = tug.stuck ? within(tug.y * .1 + .06, -.07, .07) : within(tug.y, DEEP, HIGH) + MID; } }
    else { for (const c of beat) free[c] = free[c] * .4 + (tug ? 0 : .42 * Math.sin(t * 2.3)); if (seaOf === TIE) { const f = s => clamp(eased.x - s); out = M.allow(free, f, spare1); if (tug) pulled(f); } else if (tug) free[tug.c] = within(tug.y, DEEP, HIGH); }
    for (let c = 0; c < N; c++) { const to = (base + out[c]) * k; if (live()) { sea.x[c] = to; sea.v[c] = 0; } else sea.x[c] += (to - sea.x[c]) * (1 - Math.exp(-dt * 16)); } return on || busy;
  }
  /* what a hand can do with a square: the part of its movement that the ties allow. If hardly anything is left, the square only gives a little */
  /* untested: a square that goes down as another goes up, which is only so for a moment while the ties are on their way */
  function pulled(f) { one.fill(0); one[tug.c] = 1; M.allow(one, f, spare2); const r = spare2[tug.c], stuck = r < .02, u = c => spare2[c] / r; let y = tug.y; if (!stuck) for (let c = 0; c < N; c++) { const k = u(c); if (k > .01) y = within(y, DEEP / k, HIGH / k); else if (k < -.01) y = within(y, HIGH / k, DEEP / k); } for (let c = 0; c < N; c++) spare1[c] += stuck ? c === tug.c ? within(y * .1, -.07, .07) : 0 : u(c) * y; tug.stuck = stuck; }
  /* the page pulls a square itself, for who does not */
  const tow = c => { tug = { c, y0: 0, y: 1.1 }; plans = []; later(1.1, () => letGo()); }, letGo = () => { if (!tug) return; const { stuck, c } = tug; tug = null; now.pulling = false; if (stage) stage.style.cursor = ''; SCENE[goal].pulled(stuck, c); wake(); };
  const lateOf = new Int16Array(ALL); IDS[16].forEach((w, i) => { lateOf[w] = M.when[i]; });
  const tieAt = t => { t = Math.round(t); ties = t; const L = new Uint8Array(ALL); for (const w of IDS[16]) L[w] = lateOf[w] < t ? 1 : 0; shine(L, (w, on) => on ? (w * 7 % 11) * .03 : 0, { m: 16 }); stirAll(0); M.stages.forEach((s, i) => { for (const [x] of s.pairs) if (i < t) { stir(x, 1); if (i === t - 1) flash(x, SIXTEEN[x]); } }); tell(''); wake(); }, tied = () => { if (film) { stop(); tieAt(M.stages.length); } };
  const pinAt = n => { n = Math.round(n); pinned = n; $('#tied2').textContent = n; $('#ways2').textContent = 56 - 3 * n; const w = whole14(), L = heads(w); if (n && L[n - 1] !== undefined) flash(L[n - 1], w[L[n - 1]]); wake(); };
  /* the board of the reader with the last piece in, and which pair takes away which squares: its own two, and one more */
  const whole14 = () => { const w = [...mine], [a, b] = lamps(mine); if (b !== undefined) { w[a] = b; w[b] = a; } return w; };
  function pinning() { const w = whole14(), P = heads(w), left = new Set(w.flatMap((v, c) => v === DOT ? [c] : [])); pins = Array(N).fill(99); P.forEach((c, n) => { pins[c] = pins[w[c]] = n; let best = -1, d = 1e9; for (const e of left) { const k = Math.hypot((e >> 2) - (c >> 2), (e & 3) - (c & 3)) + (e >> 2 === 4 || e >> 2 === 9 ? 6 : 0); if (k < d) { d = k; best = e; } } left.delete(best); pins[best] = n; }); }

  /* ---- dots, and the six ways to choose two columns ---- */
  const DUO = Light.TWO.map(([a, b]) => { const i = document.createElement('i'); for (let c = 0; c < 4; c++) { const e = document.createElement('b'); if (c === a || c === b) e.className = 'on'; i.append(e); } $('.duos').append(i); return i; });
  /* the squares of the first dot of each row, and for each of the six ways the row that uses it */
  const firsts = () => Array.from({ length: 14 }, (_, i) => 4 * i + [0, 1, 2, 3].find(a => mine[4 * i + a] === DOT)), twins = () => Light.TWO.map(([a, b]) => Array.from({ length: 14 }, (_, i) => i).find(i => mine[4 * i + a] === DOT && mine[4 * i + b] === DOT));
  /* which rectangle has four dots in its corners, with one more at c */
  const shut = (who, c) => H14.closed(who, c).map(w => IDS[14][w]);

  /* ---- the small boards ---- */
  let first = none(2), three = 0, crossed = false; const E = EMPTY, D = DOT, TRIO = [E, E, D, E, E, D, D, E], SWAP = [[5, D, E, E, D, 0, E, E], [5, 4, E, E, 1, 0, E, E]];

  /* The house goes dark, and only the way of the light to one window is lit: the rectangle starts at a lamp, and one of its corners goes over pair after pair */
  function trace(s, w) {
    const { first: a, over: L } = follow(s, w), T = Math.max(.34, Math.min(.68, 3.4 / Math.max(1, L.length))), lit = new Uint8Array(ALL), on = (v, late) => { lit[v] = 1; shine(lit, () => late, { m: s.m }); }, f = a >= 0 ? s.by[a] : null, start = f ? f.lamp ?? f.cross[0] : L[0].x; stop(); calmly(); stirAll(0); tell(''); shine(lit, v => dist(v, start) * .025, { m: s.m });
    later(.48, () => { if (f) { frameAt(...corners(a)); on(a, .22); } if (f && f.lamp !== undefined) { lift.v[f.lamp] += 6; tell('It starts at a lamp.'); } else if (f) { for (const c of f.cross) { stir(Math.min(c, s.who[c]), 1); flash(c, s.who[c]); } tell('It starts where two pairs cross.'); } else { mark[L[0].x] = mark[L[0].y] = .5; tell('It starts at a pair that lies in one line.'); } });
    L.forEach((f, n) => later(1.2 + n * T, () => { mark.fill(0); stir(Math.min(f.x, f.y), 1); flash(f.x, f.y); frameAt(f.y, f.z); on(f.to, Math.min(.32, T * .65)); if (n) tell('And on, over the next pair.'); else tell('One corner goes over a pair to its other half: the new rectangle is lit too.'); }));
    later(1.2 + L.length * T + (L.length > 0) * .4, () => { tell(!L.length ? 'No pair is needed here: this window is lit from the start.' : L.length === 1 ? 'One step over a pair, and the light is here.' : 'The light gets here in {0} steps, each of them over a pair.', L.length); done(); });
  }
  /* the scenes with a whole board that is lit: a window under the pointer shows its rectangle, a half its other half, and a press follows the light */
  const FILMED = s => ({ hover(c, w) { if (plans.length || film) return; if (w >= 0 && WIN[w].j < s().m) frameAt(...corners(w)); else unframe(); link(c); }, press(c, w) { if (w >= 0 && WIN[w].j < s().m) trace(s(), w); }, hot: (c, w) => w >= 0 });

  const LASTS = { landed, press(c) { if (c === air.a || c === air.b) toggle(); }, main: toggle, hot: c => c === air.a || c === air.b };

  /* ---- the scenes. c is a square and w a window, or -1. point: at once under a mouse, hover: when it rests, press, drag, and main: what the first button does ---- */
  const SCENE = {
    [COVER]: { enter() { lastPiece(FIRST); }, ...LASTS },
    [ONE]: {
      enter() { if (!this.left().length) first = none(2); lay(first); this.see(-1); this.next(.8); }, /* the front ones first: a dot that waits over them does not hide the window */ left: () => [1, 5, 0, 4].filter(c => first[c] === EMPTY), next(late) { const L = this.left(); offer(L.length ? L[0] : -1, DOT, late); },
      see(c) { const n = this.left().length; shine(litOn(first), () => .22, { m: 2, late: .06 }); if (n) return tell(n === 1 ? 'One lamp is enough: the window is lit.' : '{0} lamps, and the window is lit.', n); tell('No lamp is left, and the window is dark. The last dot cannot stay.'); later(1.5, () => { first[c] = EMPTY; lay(first); shine(FULLY, () => .16, { m: 2 }); tell('Three dots fit here. One square has to stay free.'); done(); }); },
      point(c) { if (c >= 0 && !plans.length && first[c] === EMPTY) offer(c, DOT); }, press(c) { if (c < 0 || plans.length) return; if (first[c] === DOT) { first[c] = EMPTY; lay(first); offer(c, DOT, .3); return this.see(c); } first[c] = DOT; drop(c, DOT, release(c)); this.see(c); if (!plans.length) this.next(.45); }, main() { const L = this.left(); if (L.length) this.press(L[0]); }, hot: c => c >= 0 },
    [EVERY]: {
      /* The rectangle glides, and its window with it. First the page shows how: farther apart, and the window climbs; both rows to one side, and it goes along; other columns, and it is the next one */
      enter(was) { this.hold = null; lay(none(14), sweep); shine(FULLY); const [x, ...L] = [[12, 34], [4, 50], [28, 50], [29, 51]]; if (was !== null && was < EVERY && !seen.has(EVERY) && !live()) { tell(''); later(.85, () => this.show(...x)); L.forEach((q, n) => later(2.1 + n * 1.1, () => this.show(...q))); } else this.show(...x); seen.add(EVERY); },
      show(a, b) { frameAt(a, b); const [i, p, j, q] = frame.to; for (let c = 0; c < N; c++) dim[c] = ((c >> 2) === i || (c >> 2) === j) && ((c & 3) === p || (c & 3) === q) ? 1 : .3; tell('Rows {0} and {1}, columns {2} and {3}.', Math.min(i, j) + 1, Math.max(i, j) + 1, Math.min(p, q) + 1, Math.max(p, q) + 1); },
      /* On the board the corner that is nearest goes with the hand, and the opposite one stays. In its row or its column there is no rectangle, so there the last one is kept */
      point(c, w = -1) { if (c < 0) this.hold = null; if (c < 0 && w < 0) return; plans = []; if (!frame.on) this.show(12, 34); if (w >= 0) this.show(...corners(w)); else { const [i, p, j, q] = frame.to, r = c >> 2, a = c & 3, near = (v, x, y) => Math.abs(v - x) < Math.abs(v - y) || Math.abs(v - x) === Math.abs(v - y) && x > y, h = this.hold ||= { r: near(r, i, j) ? j : i, a: near(a, p, q) ? q : p }; this.show(4 * h.r + h.a, 4 * (r === h.r ? i === h.r ? j : i : r) + (a === h.a ? p === h.a ? q : p : a)); } done(); },
      press(c, w) { this.point(c, w); this.hold = null; }, drag(a, b) { if (!this.hold) this.point(a); this.point(b); }, main() { const L = IDS[14].filter(w => WIN[w].j - WIN[w].i < 10 && w !== frame.window); this.press(-1, L[Math.floor(Math.random() * L.length)]); }, hot: (c, w) => c >= 0 || w >= 0 },
    [DOTS]: {
      /* the reader starts with nothing on the board, and finds only the own dots when coming back */
      enter() { lay(dots, sweep); shine(FULLY); this.see(); }, see() { const n = count(dots).dots, open = n < 20 && dots.some((v, c) => v !== DOT && !H14.closed(dots, c).length); $('#dots').disabled = n === 20; $('#nodots').disabled = !n; tell(n === 20 ? 'All twenty, and every window is lit.' : !n ? 'Choose a square for the first one.' : open ? '{0} of 20 dots.' : '{0} dots, and no other fits. One of them is in the way.', n); if (n === 20) { done(DOTS); offer(-1); } else undone(DOTS); },
      fits: c => c >= 0 && dots[c] !== DOT && count(dots).dots < 20, point(c) { offer(this.fits(c) ? c : -1, DOT); }, hover(c) { const L = this.fits(c) ? shut(dots, c) : []; shine(FULLY.map((v, w) => L.includes(w) ? 0 : 1), null, { sky: false }); if (L.length) { frameAt(...corners(L[0])); tell('Not here: these would be four dots around a rectangle.'); } else { unframe(); this.see(); } },
      press(c) { if (c < 0) return; const w = [...dots]; if (w[c] === DOT) { w[c] = EMPTY; lay(w); } else { if (!this.fits(c)) return; if (shut(w, c).length) { hand.at[1].v = -14; lift.v[c] -= 4; return this.hover(c); } w[c] = DOT; drop(c, DOT, release(c)); } this.now(w); }, now(w) { mark20(w); unframe(); shine(FULLY); this.see(); }, all(w) { lay(w, sweep); this.now(w); }, main() { this.all(twenty(dots)); }, hot: c => c >= 0 },
    [TWENTY]: {
      enter(was) { ready(); lay(bare(mine), sweep); shine(FULLY); if (seen.has(TWENTY) || was === null) this.at(20); else this.run(); seen.add(TWENTY); }, run() { play(-3, 20, 5, n => this.at(Math.max(0, n))); }, at(n) { const F = firsts(), P = twins(), more = Math.max(0, n - 14); mark.fill(0); dim.fill(.3); F.forEach((c, i) => { if (i < n) mark[c] = RISE; }); P.forEach((i, k) => { DUO[k].classList.toggle('used', k < more); if (k < more) for (const a of Light.TWO[k]) mark[4 * i + a] = RISE * 2.2; }); $('#singles').textContent = Math.min(n, 14); $('#doubles').textContent = more; $('#twenty').textContent = Math.min(n, 14) + more; wake(); },
      hover(c) { if (film) return; const k = c >= 0 ? twins().indexOf(c >> 2) : -1; DUO.forEach((e, i) => e.classList.toggle('hot', i === k)); if (k >= 0) tell('Row {0} uses columns {1} and {2}, and no other row does.', (c >> 2) + 1, Light.TWO[k][0] + 1, Light.TWO[k][1] + 1); else tell(''); }, press(c) { this.hover(c); }, hot: c => c >= 0 && twins().includes(c >> 2) },
    [PAIR]: {
      /* first a dot on the raised square, which cannot stay, and then a pair, which can */
      enter() { three = did.has(TASK[PAIR][1]) ? 3 : did.has(TASK[PAIR][0]) ? 1 : 0; lay(three === 3 ? this.full : TRIO); stirAll(1); this.set(); }, full: [1, 0, D, E, E, D, D, E],
      set() { say(MAIN[PAIR], three < 1 ? 'Put a dot' : three < 3 ? 'Put a pair' : 'Take it off'); if (three < 1) { raise([1], .3); offer(1, DOT, .8); shine(FULLY, null, { m: 2 }); tell(''); } else if (three < 3) { raise([0, 1], .3); offer(-1); above(0, 1, 1.05, 1); shine(FULLY, null, { m: 2 }); tell(''); } else { raise([]); air.down = true; air.y.x = air.to = 14; frameAt(1, 6); shine(FULLY, null, { m: 2 }); tell('The pair hands the light on: this window has no lamp, and is lit too.'); } },
      main() { if (plans.length) return; if (three === 3) { three = 1; undone(PAIR, 1); lay(TRIO); air.y.x = 5; air.y.v = 0; unframe(); return this.set(); } if (three === 1) { if (!air.to) return; raise([]); air.to = 0; air.y.v = 2; return wake(); } raise([]); drop(1, DOT, release(1)); shine(litOn([E, D, D, E, E, D, D, E]), () => .24, { m: 2, late: .08 }); frameAt(1, 6); tell('Four dots and no lamp: this window goes dark. The dot cannot stay.'); later(1.55, () => { lay(TRIO); unframe(); shine(FULLY, () => .16, { m: 2 }); done(PAIR, 0); }); later(2.2, () => { three = 1; this.set(); }); },
      /* the pair is down: the window beside a lamp is lit at once, and the other one when the spark has gone over */
      landed() { if (three !== 1) return; three = 2; air.down = true; air.y.x = air.to = 14; drop(0, 1, .001); drop(1, 0, .001); for (const c of [0, 1]) lift.v[c] -= 5; const w = windowOf(1, 6), L = Uint8Array.from(FULLY); L[w] = 0; shine(L, null, { m: 2, sky: false }); later(.35, () => { frameAt(0, 6); tell('This rectangle has a lamp, so its window is lit.'); }); later(1.4, () => { flash(0, 1); tell('The pair hands the light on: this window has no lamp, and is lit too.'); }); later(1.65, () => { frameAt(1, 6); shine(FULLY, () => .16, { m: 2 }); }); later(2.1, () => { three = 3; say(MAIN[PAIR], 'Take it off'); done(PAIR, 1); }); },
      press(c) { if (c === 1 || c === 0 && three === 1) this.main(); }, hot: c => !plans.length && (c === 1 || c === 0 && three === 1) },
    [BUILD]: {
      enter() { ready(); if (own) keep(own); lay(mine, sweep); shine(FULLY); stirAll(1); dull(); score(); state(); }, point(c) { if (pick === null) offer(c >= 0 && mine[c] === EMPTY && dim[c] === 1 && count(mine).pieces < 37 ? c : -1, 0); }, hover(c) { if (pick !== null) return glance(c >= 0 ? c : null); link(c); if (c < 0 || !half(mine[c])) raise(c >= 0 && mine[c] === EMPTY ? [c] : []); },
      press(c) { if (c < 0) { if (pick !== null) { unpick(); state(); } return; } if (pick !== null) { if (c === pick) { unpick(); return state(); } if (mine[c] !== EMPTY) return; glance(c); if (can.has(c)) return join(pick, c); lift.v[c] -= 3; lift.v[pick] -= 3; return; } if (half(mine[c])) { const w = [...mine], d = mine[c]; past.push(mine); w[c] = w[d] = EMPTY; link(-1); keep(w); lay(w); dull(); score(); return state(); } if (mine[c] === EMPTY && count(mine).pieces < 37) choose(c); },
      drag(a, b, end) { if (pick === null) { if (mine[a] !== EMPTY || count(mine).pieces === 37) return; choose(a); if (pick === null) return; } if (!end) return glance(b < 0 ? null : b); this.press(b); }, main: assist, leave() { if (pick !== null) unpick(); }, hot: c => c >= 0 && mine[c] !== DOT, ok: c => pick !== null ? can.has(c) || c === pick : mine[c] !== DOT },
    [LIGHT]: { enter(was) { finish(); score(); S14 = turnsOf(mine); lay(mine, sweep); shown = -9; if (seen.has(LIGHT) || was === null) spreadAt(S14.most); else play(-3, S14.most, 2.4, t => spreadAt(Math.max(-1, t))); seen.add(LIGHT); }, ...FILMED(() => S14), main() { /* one that starts at a lamp and takes a few steps */ const L = IDS[14].filter(w => { const { first: a, over } = follow(S14, w); return a >= 0 && S14.by[a].lamp !== undefined && over.length > 2 && over.length < 7; }); trace(S14, L[Math.floor(Math.random() * L.length)]); } },
    [MORE]: { enter() { finish(); score(); lastPiece(mine); }, ...LASTS },
    [CROSS]: { enter() { this.set(0); }, set(late) { const w = SWAP[+crossed]; lay(w); stirAll(+crossed); shine(litOn(w), () => late, { m: 2 }); say(MAIN[CROSS], crossed ? 'Swap them back' : 'Swap them'); tell(crossed ? 'The two pairs cross, and their window is lit. There is no lamp.' : 'One pair and two dots: the window is dark.'); if (!crossed) undone(CROSS); }, main() { if (plans.length) return; crossed = !crossed; this.set(crossed ? 1.1 : .3); if (crossed) { later(.6, () => { flash(0, 5); flash(1, 4, .12); }); later(1.4, () => done(CROSS)); } }, press(c) { if (c === 1 || c === 4) this.main(); }, hot: c => c === 1 || c === 4 },
    [SIXT]: { enter(was) { lay(SIXTEEN, sweep); shown = -9; if (seen.has(SIXT) || was === null) sixteenAt(S16.most); else play(-7, S16.most, 4, t => sixteenAt(Math.max(0, t))); seen.add(SIXT); }, ...FILMED(() => S16), main() { trace(S16, IDS[16][Math.floor(Math.random() * 720)]); } },
    [MOVE]: { enter() { lay(SIXTEEN, sweep); stirAll(0); shine(new Uint8Array(ALL), w => (WIN[w].j - WIN[w].i) * .04, { m: 16 }); tell(''); }, pull: true, pulled() { tell('It moves, and no other does. 64 squares have 64 ways to move.'); done(); }, main() { tow(30); }, hot: c => c >= 0 },
    [TIE]: { enter(was) { lay(SIXTEEN, sweep); if (seen.has(TIE) || was === null) tieAt(M.stages.length); else play(-1, M.stages.length, 2.1, t => tieAt(Math.max(0, t))); seen.add(TIE); }, pull: true, grab: tied, pulled(stuck, c) { tell(beat.includes(c) ? 'This one still moves, and its neighbour goes with it. That is the only way left.' : 'This one is held. It cannot move at all.'); done(); }, main() { tied(); tow(2); }, hot: c => c >= 0 },
    [FOUR]: { enter(was) { finish(); score(); pinning(); const w = whole14(), s = turnsOf(w); lay(w, sweep); shine(lightAt(s, 99)); for (const c of heads(w)) stir(c, s.woke[c] >= 0); /* which three squares a pair holds is only a drawing of the sum */ tell('As drawn, a pair holds three.'); if (seen.has(FOUR) || was === null) pinAt(18); else play(-5, 18, 5.5, n => pinAt(Math.max(0, n))); seen.add(FOUR); }, pull: true, pulled(stuck) { tell(stuck ? 'A pair holds this one.' : 'This one still goes up and down.'); }, hot: c => c >= 0 },
    [END]: null
  }; SCENE[END] = { ...SCENE[BUILD], enter() { finish(); lay(mine, sweep); shine(FULLY); stirAll(1); dull(); score(); tell(''); } };

  /* ---- buttons ---- */
  /* a button works on the scene that it stands in. Who presses it before the stage is there, or when it has gone on, brings that scene first */
  const on = (s, f) => { const e = typeof s === 'string' ? $(s) : s, k = steps.indexOf(e.closest('.step')); e.addEventListener('click', () => { if (goal !== k) walk(k); f(e); }); }; MAIN.forEach((e, k) => { if (e) on(e, () => SCENE[k].main()); });
  on('#nodots', () => SCENE[DOTS].all(none(14))); on('#recount', () => SCENE[TWENTY].run()); on('#undo', back); on('#rest', rest); on('#help2', assist); on('#fresh', () => { unpick(); past = []; dots = none(14); newer = false; keep(twenty(dots)); lay(mine, sweep); dull(); score(); state(); }); on('#again4', () => play(0, 18, 5.5, pinAt, true)); on('#follow', () => SCENE[SIXT].main());
  on('#again', () => { calmly(); play(-1, S14.most, 2.4, spreadAt, true); }); on('#again2', () => { calmly(); play(0, S16.most, 4, sixteenAt, true); });

  /* ---- which scene: the one whose words are in the middle ---- */
  let tops = [], since = -1e9, chase = 0, trail = [], touched = false, bound = null; const born = performance.now(), GO = .58, BACK = .42; for (const e of ['wheel', 'keydown', 'pointerdown', 'touchstart']) addEventListener(e, () => { touched = true; bound = null; }, { capture: true, passive: true });
  const measure = () => { tops = steps.map(e => e.getBoundingClientRect().top + scrollY); if (now.W) scan(); }, sceneAt = () => { let i = 0; while (i < LAST && scrollY >= tops[i + 1]) i++; const at = i + (i < LAST ? clamp((scrollY - tops[i]) / (tops[i + 1] - tops[i])) : 0); let k = goal; while (k < LAST && at > k + GO) k++; while (k > 0 && at < k - 1 + BACK) k--; return k; };
  /* a button of another scene brings that one: the stage goes at once, and the page after it. Until it is there, or a hand takes over, the scroll chooses nothing */
  function walk(k) { const r = steps[k].getBoundingClientRect(), y = r.top + scrollY + (now.side ? (r.height - innerHeight) / 2 : 0); bound = k; enter(k); scrollTo({ top: y, behavior: calm.matches ? 'instant' : 'smooth' }); }
  /* The next scene starts at once, and what a hand had begun in the last one is over. Who goes past several of them sees none until the page slows down, and then only the one that is there: nothing piles up.
     A page that the browser puts back where it was opens in its place, without playing anything */
  function scan() { const k = sceneAt(), t = performance.now(); if (bound !== null) { if (Math.abs(scrollY - tops[bound]) < innerHeight * .3) bound = null; return; } if (k === goal || chase) return; if (!touched && t - born < 1500) return enter(k, true); if (Math.abs(k - goal) === 1 && t - since > 420) { since = t; return enter(k); } trail = [[t, scrollY]]; chase = requestAnimationFrame(slower); }
  /* how fast the page goes, over the last tenth of a second: between two steps of a wheel there are frames in which it stands still */
  function slower() { chase = 0; const k = sceneAt(), t = performance.now(); if (k === goal || bound !== null) return; trail.push([t, scrollY]); while (t - trail[1][0] > 90) trail.shift(); const [a, y] = trail[0]; if (t - a > 90 && Math.abs(scrollY - y) / (t - a) * 1000 < .9 * innerHeight) { since = t; return enter(k); } chase = requestAnimationFrame(slower); }
  function enter(k, fresh = false) { if (fresh) now.settle = true; const was = fresh ? null : goal, S = SCENE[was]; if (S && S.leave) S.leave(); film = null; plans = []; owed = false; tug = null; now.pulling = false; rope.from = null; held = null; link(-1); offer(-1); mark.fill(0); lean.fill(0); dim.fill(1); gust.t = 9; goal = k; frame.on = 0; stirAll(1); if (air.down) { air.down = false; air.y.x = 14; } air.to = 14; if (k === BUILD) ready(); const cut = was === null ? null : partOf(was, k); look(VIEW[k], !k, cut); cursor.c = 4 * Math.min(cursor.c >> 2, aim.rows - 1) + Math.min(cursor.c & 3, aim.cols - 1); SCENE[k].enter(was); now.raw = false; seat(); wake(); }

  /* ---- hands ---- */
  const look2 = (e, touch) => { const r = stage.getBoundingClientRect(), x = e.clientX - r.left, y = e.clientY - r.top, S = SCENE[goal], c = squareAt(x, y, S.ok || null, touch ? .6 : .08); return { x, y, c, w: c < 0 ? windowAt(x, y) : -1 }; };
  let held = null, spot = [-1, -1], rests = 0; const seat = () => { clearTimeout(rests); spot = [-2, -2]; if (stage) stage.style.cursor = ''; };
  function hands() {
    stage.addEventListener('pointermove', e => {
      const S = SCENE[goal], touch = e.pointerType === 'touch'; if (held) { const q = look2(e, touch); if (tug) { tug.y = within(tug.y0 + (held.y - q.y) / (lens.s / V.far.x), -1, 2); return wake(); } if (S.drag && held.c >= 0 && q.c !== held.now) { held.now = q.c; if (q.c !== held.c) held.moved = true; if (held.moved) S.drag(held.c, q.c, false); } if (rope.from !== null) { loose(q); wake(); } return; } if (touch || !Flat.moved()) return;
      const q = look2(e); cursor.on = false; stage.style.cursor = S.hot && S.hot(q.c, q.w) ? S.pull ? 'grab' : 'pointer' : ''; if (rope.from !== null) { loose(q); wake(); } if (spot[0] === q.c && spot[1] === q.w) return; spot = [q.c, q.w]; if (S.point) S.point(q.c, q.w); clearTimeout(rests); rests = setTimeout(() => { if (SCENE[goal] === S && S.hover && !held) { S.hover(q.c, q.w); wake(); } }, 75);
    });
    stage.addEventListener('pointerdown', e => { if (e.pointerType === 'mouse' && e.button) return; const S = SCENE[goal], q = look2(e, e.pointerType === 'touch'); held = { c: q.c, now: q.c, w: q.w, x: q.x, y: q.y, moved: false, touch: e.pointerType === 'touch' }; if (S.pull && q.c >= 0) { plans = []; if (S.grab) S.grab(); tug = { c: q.c, y0: sea.x[q.c] - MID, y: sea.x[q.c] - MID }; stage.style.cursor = 'grabbing'; } if (!held.touch) stage.setPointerCapture(e.pointerId); cursor.on = false; wake(); });
    stage.addEventListener('pointerup', e => { if (!held) return; const S = SCENE[goal], h = held, q = look2(e, h.touch); held = null; if (tug) return letGo(); if (h.moved) S.drag(h.c, q.c, true); else if (Math.hypot(q.x - h.x, q.y - h.y) < 12 && S.press) S.press(h.c, h.w, h.touch); spot = [-2, -2]; wake(); });
    stage.addEventListener('pointercancel', () => { if (held && held.moved) { const S = SCENE[goal]; if (S.leave) S.leave(); S.enter(goal); } held = tug = null; now.pulling = false; wake(); }); stage.addEventListener('pointerleave', () => { if (held) return; clearTimeout(rests); spot = [-1, -1]; const S = SCENE[goal]; if (S.point) S.point(-1); if (S.hover) S.hover(-1, -1); wake(); });
    stage.addEventListener('keydown', e => {
      const S = SCENE[goal], v = !now.side && VIEW[goal].above, m = { ArrowLeft: v ? 'a+' : 'r-', ArrowRight: v ? 'a-' : 'r+', ArrowUp: v ? 'r-' : 'a-', ArrowDown: v ? 'r+' : 'a+' }[e.key], n = Math.round(aim.rows), k = Math.round(aim.cols);
      if (m) { let r = Math.min(cursor.c >> 2, n - 1), a = Math.min(cursor.c & 3, k - 1); if (cursor.on) { const d = m[1] === '+' ? 1 : -1; if (m[0] === 'r') r = Math.max(0, Math.min(n - 1, r + d)); else a = Math.max(0, Math.min(k - 1, a + d)); } cursor.on = true; cursor.c = 4 * r + a; e.preventDefault(); if (S.point) S.point(cursor.c); if (S.hover) S.hover(cursor.c, -1); }
      else if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); if (!cursor.on) { cursor.on = true; return wake(); } if (S.pull) tow(cursor.c); else if (S.press) S.press(cursor.c, -1, true); } else if (e.key === 'Escape') { if (pick !== null) { unpick(); state(); } cursor.on = false; } else return; wake();
    }); stage.addEventListener('blur', () => { cursor.on = false; wake(); });
  }

  /* the buttons whose words change are written at once: a translator that comes later finds them as they will be */
  for (const [k, s] of [[COVER, 'Put it in'], [MORE, 'Put it in'], [PAIR, 'Put a dot'], [CROSS, 'Swap them']]) say(MAIN[k], s);
  for (const s of ['#undo', '#nodots']) $(s).disabled = true; $('#help2').hidden = true;
  stage = View.start($('#stage'), () => { measure(); goal = sceneAt(); enter(goal, true); }); new ResizeObserver(measure).observe($('.house .steps')); addEventListener('scroll', scan, { passive: true }); addEventListener('resize', measure); hands();
  window.__room = { __proto__: View, SCENE, get mine() { return goal === DOTS ? dots : mine; }, set mine(who) { newer = false; keep(who); }, get film() { return film; }, get plans() { return plans; }, get pick() { return pick; }, get can() { return can; }, get goal() { return goal; }, get tug() { return tug; } };
})();
