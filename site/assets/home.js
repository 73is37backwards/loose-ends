(function () {
  'use strict';
  const $ = s => document.querySelector(s), $$ = s => [...document.querySelectorAll(s)], { clamp, ease, mix, follow } = Flat, { win, turn, thread, swing, spot } = Stage;
  const N = 24, fmt = x => x.toLocaleString('en-US'), name = t => t.map(v => v + 1).join('–'), calm = Shell.calm, { count, words } = Shell;

  /* ---- the story: the scroll chooses the scene, and the drawing goes there ---- */
  const SCENES = ['hero', 'rule', 'chaos', 'chaos2', 'fan', 'sweep', 'grow'], FILL = [.07, .07, .07, .07, .86, .3, .86], TINT = ['analysis', 'number', 'analysis', 'combinatorics', 'graph', 'number', 'algebra'];
  const still = i => i / N, FAN = Stage.fan(N), RULE = [{ id: 'x1', v: [0, 6, 15], c: 0, fill: .82 }, { id: 'x2', v: [0, 9, 18], c: 1, fill: .82 }], CLASH = S3.clash(RULE[0].v, RULE[1].v);
  let seed = 44, chaos = [], before = [], loom = null, q = 0, pace = 0, goal = 0, want = N, scene = 0, sweeping = 0; const size = { x: N, v: 0 };

  /* where two sides cross */
  const meet = h => { const [a, b, c, d] = [...h.p, ...h.q].map(i => Flat.on(0, 0, i / N, 1)), D = (b[0] - a[0]) * (d[1] - c[1]) - (b[1] - a[1]) * (d[0] - c[0]), k = ((c[0] - a[0]) * (d[1] - c[1]) - (c[1] - a[1]) * (d[0] - c[0])) / D; return [mix(a[0], b[0], k), mix(a[1], b[1], k)]; };

  /* a full circle in random order. Two neighbours never share most of their triangles, so that each point shows its own. */
  function reseed() {
    let F; const deg = v => F.filter(t => t.includes(v)).length; do F = S3.randomFull(N, ++seed); while (Array.from({ length: N }, (_, v) => v).some(v => { const u = (v + 1) % N, a = Math.min(deg(v), deg(u)); return a < 7 || F.filter(t => t.includes(v) && t.includes(u)).length > .62 * a; }));
    const L = F.map(v => { const g = Math.min(v[1] - v[0], v[2] - v[1], N - v[2] + v[0]); return { id: 'R' + S3.key(v), v, c: g === 1 ? 0 : g < 4 ? 1 : 2, a: v.map(still) }; }), used = new Set(), pairs = [];
    /* every triangle of the fan takes the nearest random one, which becomes it by sliding its corners along the rim */
    for (const f of FAN.tris) { let best = null, cost = 9; for (const x of L) if (!used.has(x)) for (let r = 0; r < 3; r++) { const d = f.a.reduce((s, b, i) => s + Math.abs(turn(x.a[(i + r) % 3], b)), 0); if (d < cost) { cost = d; best = [x, r]; } } used.add(best[0]); pairs.push({ ...best[0], c2: f.c, from: [0, 1, 2].map(i => best[0].a[(i + best[1]) % 3]), by: f.a.map((b, i) => turn(best[0].a[(i + best[1]) % 3], b)) }); }
    before = loom ? [...before.map((x, i) => ({ ...x, u0: gone(x, i) })), ...chaos.map(x => ({ ...x, id: 'o' + x.id, way: loom.by.get(x.id).way, u0: swing(woven(x)) }))].filter(x => x.u0 > .002) : []; chaos = [...L.filter(x => !used.has(x)).sort((a, b) => b.c - a.c), ...pairs]; loom = weave(chaos);
  }
  /* one thread weaves the whole circle. Every triangle starts at the point where the one before it ended: the first ones slowly, one by one, so that they
     can be followed, and then faster and faster. Once, early on, the thread tries a triangle that clashes: it stops at the side it may not cross, and goes back */
  function weave(L) {
    const left = new Set(L), by = new Map(), done = [], hits = [], tone = []; let at = 0, t = before.length ? .45 : .2, stop = null;
    const deg = v => { let k = 0; for (const x of left) if (x.v.includes(v)) k++; return k; }, wide = v => Math.min(v[1] - v[0], v[2] - v[1], N - v[2] + v[0]);
    while (left.size) {
      const i = done.length;
      if (i === 5) {
        let best = null; for (const v of S3.triples(N)) if (v.includes(at) && wide(v) > 4) { const h = S3.blocker(v, done.map(x => x.v)); if (!h || h.r !== at) continue; const o = h.p.every(p => v.includes(p)) ? [h.p, h.q] : [h.q, h.p], x = meet(h), far = Math.min(...o[0].map(p => Math.hypot(spot(p / N)[0] - x[0], spot(p / N)[1] - x[1]))); if (!best || far > best.far) best = { far, x, side: o[1], from: at, by: o[0][0] }; }
        if (best) { stop = { ...best, t: t + .1 }; t += 1.2; }
      }
      let next = null, score = -1e9; for (const x of left) { const has = x.v.includes(at), near = has ? 0 : Math.min(...x.v.map(v => Math.abs(turn(at / N, v / N)))), s = (has ? 100 : -100 * near) + (i < 14 ? Math.min(6, wide(x.v)) - (tone[0] === x.c ? 5 : 0) - (tone[1] === x.c ? 2 : 0) : 0) + (i * 7 + x.v[1] * 5) % 3; if (s > score) { score = s; next = x; } }
      left.delete(next); tone.unshift(next.c); const a = next.v.includes(at) ? at : next.v.reduce((b, v) => Math.abs(turn(at / N, v / N)) < Math.abs(turn(at / N, b / N)) ? v : b), [b, c] = next.v.filter(v => v !== a).sort((p, q) => deg(p) - deg(q));
      const slow = Math.exp(-i / 6), d = .3 + .22 * slow; by.set(next.id, { t, d, n: i, way: [a, b, c] }); hits.push([t + d * .5, b, i], [t + d, c, i]); done.push(next); at = c; t += .0085 + .37 * slow;
    }
    hits.sort((p, q) => p[0] - q[0]); const end = Math.max(...[...by.values()].map(x => x.t + x.d)); return { by, stop, hits, order: done, t: calm.matches ? end + 9 : 0, end, last: at, hit: 0, landed: -1 };
  }
  const RETURN = 1.15, total = $$('[data-chaos]');
  /* the time of the loom goes on: points swing when the thread touches them, and the number counts the triangles that are there */
  function spin(dt) {
    const o = loom; if (calm.matches && !o.full) { o.t = o.end + 9; o.full = true; before = []; } if (o.t <= o.end + .8) { o.t += dt; for (; o.hit < o.hits.length && o.hits[o.hit][0] <= o.t; o.hit++) stage.pluck(o.hits[o.hit][1], 4 + 9 * Math.exp(-o.hits[o.hit][2] / 9)); if (o.t >= o.end && !o.full) { o.full = true; before = []; stage.ripple(o.last); } }
    let k = 0; for (const x of o.order) { const y = o.by.get(x.id); if (y.t + y.d <= o.t) k++; } if (k !== o.landed) { o.landed = k; total.forEach(e => e.textContent = k); } return o.t < o.end + .8;
  }
  /* how much of an old triangle is still there */
  const gone = (x, i) => x.u0 * swing(1 - clamp((loom.t - i / before.length * .22) / .3));
  const woven = x => { const y = loom.by.get(x.id); return clamp((loom.t - y.t) / y.d); };
  /* the way to another scene: it starts and ends gently and keeps its speed when the goal changes, so it never jumps, stops or overshoots */
  function travel(dt) {
    if (calm.matches) { q = goal; pace = 0; return; } /* what was pointed at comes back first */ if (q === scene && stage.dim > .04) return; const W = 4.4, x = q - goal, a = (pace + W * x) * dt, e = Math.exp(-W * dt), to = (x + a) * e;
    if (Math.abs(to) < .004 && Math.abs(pace) < .1 || to * x < 0) { q = goal; pace = 0; } else { q = goal + to; pace = (pace - W * a) * e; }
  }
  /* the drawing answers to the pointer when it is all there */
  function model(t, dt) { const m = shape(t, dt); m.rests = q === goal && (q > 3 || loom.t >= loom.end); stage.part = SCENES[scene] === 'fan' ? wish : -1; return m; }
  let wish = -1;
  function shape(t, dt) {
    travel(dt); /* who goes on reading does not wait for the thread; who asks for a new circle sees it woven */ let busy = spin(dt * (loom.asked ? 1.25 : q > 1.3 ? 1 + 5 * clamp(q - 1.3) : 1)); if (q !== goal) busy = true; if (Flat.glide(size, want, dt, 24, .004) && q > 5) busy = true;
    const now = Math.round(q); if (now !== scene) enter(now);
    const k = Math.min(5, Math.floor(q)), e = q - k, fill = mix(FILL[k], FILL[k + 1], ease(e)), M = chaos.length;
    if (k > 3) { const F = q <= 5 ? FAN : Stage.fan(mix(N, size.x, ease(e))); return { ...F, fill, busy }; }
    /* sixteen of the 24 points slide into the other eight, and back */
    const r = k === 0 ? e : k === 1 ? 1 - e : 0, g = ease(r), pos = v => (v + (v % 3 === 1 ? -g : v % 3 === 2 ? g : 0)) / N, /* the thread goes back the way it came: the last one woven is the first one to go */ fade = k === 0 ? i => 1 - win(e, M - 1 - i, M) : k === 1 ? i => win(e, i, M) : null, tris = [];
    const ends = [], pts = way => way.map(v => spot(pos(v))), draw = (x, way, u, glow) => tris.push({ ...x, p: thread(pts(way), u), glow });
    /* the old ones are pulled out by the same thread, and make room for the new ones */
    if (before.length && k < 3) before.forEach((x, i) => { const u = gone(x, i) * (fade ? fade(i) : 1); if (u > .002) draw(x, x.way, u, 0); });
    chaos.forEach(x => {
      const s = woven(x); if (!s) return; const y = loom.by.get(x.id), i = y.n, young = s < 1 || loom.t - y.t - y.d < .7;
      if (k === 3) { const u = swing(e * 1.6 - .6 * i / (M - 1)); if (x.by) tris.push({ ...x, m: u, k: s, a: x.from.map((a, j) => a + x.by[j] * u) }); else if (u < 1) draw(x, y.way, Math.min(swing(s), 1 - u), 0); return; }
      const f = fade ? fade(i) : 1, u = swing(s) * f, glow = young ? (s < 1 ? .5 * clamp(s * 4) : .5 * (1 - (loom.t - y.t - y.d) / .7) ** 2) : 0; if (young) busy = true; if (u <= .002) return;
      if (u >= 1) tris.push(young ? { ...x, glow } : x); else { draw(x, y.way, u, glow); if (s < 1) ends.push([tris[tris.length - 1].p[2], f]); }
    });
    if (ends.length > 3) for (const x of ends) x[1] *= 3 / ends.length;
    /* the one that clashes goes as far as it can. It waits there for a moment, in red, and runs back the way it came */
    let stop = null; const S = loom.stop, T = S ? loom.t - S.t : -1; if (S && T > 0 && T < RETURN && k < 3 && !r) { const go = T < .42 ? swing(T / .42) : T < .8 ? 1 : 1 - swing((T - .8) / .35), way = [spot(S.from / N), spot(S.by / N), S.x], p = thread(way, go), A = Math.hypot(way[1][0] - way[0][0], way[1][1] - way[0][1]), bent = p[1] !== p[2]; stop = { p: bent ? p : [p[0], p[2]], s: S.side, k: T < .42 ? 0 : T < .8 ? Flat.out((T - .42) / .2) : 1 - swing((T - .8) / .2) }; }
    /* then the two of the rule, one after the other, and last the crossing */
    RULE.forEach((x, i) => { const u = swing((r - .22 - i * .24) / .44); if (u) tris.push({ ...x, p: thread(pts(x.v), u) }); });
    return { pos, count: N, n: mix(N, 8, g), step: r === 1 ? 3 : 1, fill, tris, busy, ends, stop, clash: r > .9 ? [CLASH, swing((r - .9) / .1)] : null };
  }
  const legend = $$('.legend button'), drop = () => { sweeping++; stage.marks = []; stage.trace = []; $('#bar').style.transform = 'scaleX(0)'; };
  const stage = new Stage($('#stage'), { glass: true, touch: true, model }), pins = new Pins(stage, $('#pins'), pick), have = new Set(FAN.tris.map(f => S3.key(f.v))), F24 = FAN.tris.map(f => f.v);
  stage.test = t => have.has(S3.key(t)) ? { has: true } : { hit: S3.blocker(t, F24) };
  function enter(s) { scene = s; drop(); point(legend.findIndex(b => b.matches(':focus-visible'))); stage.peek(-1); stage.pick([]); pins.set(SCENES[s] === 'sweep' ? N : 0); pins.mark([]); words($('#say')); $('.story').style.setProperty('--t', `var(--${TINT[s]})`); }

  /* a scene gives way when the scroll is 6 tenths of the way to the next one, in either direction. Between 4 and 6 tenths nothing
     changes, so that small touches around the border do not start anything. What starts is always finished. */
  const steps = $$('.step'); let tops = [];
  const measure = () => { tops = steps.map(e => e.getBoundingClientRect().top + scrollY); look(); };
  /* a page that opens in the middle, after a reload or on the way back, opens as it would be if one had read down to there: nothing of what is above is played.
     The browser puts the page in its place some time after the start, and before anybody has touched it */
  let arriving = true; const settled = () => { arriving = false; }; for (const k of ['wheel', 'touchstart', 'pointerdown', 'keydown']) addEventListener(k, settled, { passive: true, once: true }); addEventListener('load', () => setTimeout(settled, 250), { once: true });
  function arrive() { const o = loom, s = $('.story'); q = goal; pace = 0; o.t = o.end + 9; o.full = true; o.hit = o.hits.length; before = []; s.style.transition = 'none'; enter(goal); s.offsetWidth; s.style.transition = ''; }
  function look() { const y = scrollY; let i = 0; while (i < tops.length - 1 && y >= tops[i + 1]) i++; const f = i < tops.length - 1 ? clamp((y - tops[i]) / (tops[i + 1] - tops[i])) : 0; const at = i + f; while (at > goal + .6) goal++; while (at < goal - .6) goal--; if (goal !== q) { if (arriving) arrive(); stage.kick(); } }
  addEventListener('scroll', look, { passive: true }); new ResizeObserver(measure).observe($('.steps')); addEventListener('resize', measure);
  $('#again').onclick = () => { reseed(); loom.asked = true; stage.kick(); };
  /* pointing at a line of the legend shows only its triangles */
  function point(i) { wish = i; legend.forEach((b, k) => b.classList.toggle('on', k === i)); stage.kick(); }
  legend.forEach((b, i) => { let finger = false; b.onpointerdown = e => { finger = e.pointerType === 'touch'; }; b.onpointermove = e => { if (e.pointerType !== 'touch' && wish !== i && Flat.moved()) point(i); }; b.onfocus = () => { if (b.matches(':focus-visible')) point(i); }; b.onclick = () => point(finger && wish === i ? -1 : i); b.onpointerleave = e => { if (e.pointerType !== 'touch') point(-1); }; b.onblur = () => point(-1); });

  /* pick three points on the full circle */
  function pick(i) {
    drop(); let sel = stage.sel.length === 3 ? [] : stage.sel; if (stage.sel.length === 3) stage.pick([]);
    sel = sel.includes(i) ? sel.filter(v => v !== i) : [...sel, i]; pins.mark(sel); stage.pick(sel);
    if (sel.length < 3) { words($('#say'), sel.length === 1 ? 'Pick two more points.' : sel.length ? 'Pick one more point.' : ''); return; }
    const t = [...sel].sort((a, b) => a - b), { has, hit } = stage.test(t);
    if (has) words($('#say'), 'Triangle {0} is already there. Try another.', name(t)); else words($('#say'), 'Triangles {0} and {1} clash: they share point {2} and the opposite sides cross.', name(t), name(hit.s), hit.r + 1);
  }
  /* every missing triangle is tried, and leaves a red dot where it crosses one that is there: the first ones slowly enough to be seen */
  $('#sweep').onclick = () => {
    const miss = S3.triples(N).filter(t => !have.has(S3.key(t))), seen = new Set(); drop(); stage.pick([]); pins.mark([]);
    const me = sweeping, T = calm.matches ? 0 : 5200, t0 = performance.now(); let done = 0, fit = 0, shownAt = -1; words($('#say'));
    (function run(now) {
      if (sweeping !== me || SCENES[scene] !== 'sweep') return;
      const upto = T ? Math.min(miss.length, Math.ceil(miss.length * clamp((now - t0) / T) ** 2.4)) : miss.length;
      for (; done < upto; done++) { const hit = S3.blocker(miss[done], F24); /* untested: the theorem says that nothing fits */ if (!hit) { fit++; continue; } const k = [...hit.p, ...hit.q].join(); if (!seen.has(k)) { seen.add(k); stage.marks.push(meet(hit)); } }
      if (T && done < miss.length && done !== shownAt) { shownAt = done; stage.trace.push({ v: miss[Math.max(0, done - 1)], k: 1 }); } stage.kick(); $('#bar').style.transform = `scaleX(${done / miss.length})`;
      if (done < miss.length) requestAnimationFrame(run); else words($('#say'), '{0} tested. {1} fit. Each red dot is a crossing that stopped one. This checks 24 points; the proof covers every number of points.', fmt(done), fit);
    })(t0);
  };
  const LX = n => 8 + (Math.log10(n) - Math.log10(5)) / (6 - Math.log10(5)) * 424, LY = v => 116 - v * 28;
  { let d = ''; for (let i = 0; i <= 60; i++) { const n = 5 * Math.pow(2e5, i / 60); d += (i ? 'L' : 'M') + LX(n).toFixed(1) + ' ' + LY(3 - 8 / n).toFixed(1); } $('#curve').setAttribute('d', d); }
  $('#n').oninput = e => { const n = want = +e.target.value; $('#rn').textContent = n; $('#rt').textContent = 3 * n - 8; $('#rp').textContent = ((3 * n - 8) / n).toFixed(2); $('#here').setAttribute('transform', `translate(${LX(n)} ${LY(3 - 8 / n)})`); stage.kick(); };
  $('#n').oninput({ target: $('#n') });

  /* ---- game ---- */
  let n = 6, shown = 6, full = false, H = [], hint = false, uid = 0; const T = [], G = new Map(), bn = { x: 6, v: 0 };
  const board = new Stage($('#board'), { labels: true, rim: .8, model: (t, dt) => {
    let busy = Flat.glide(bn, n, dt, 7.5, .004); const pos = i => Math.min(1, i / bn.x), there = Math.ceil(bn.x - 1e-6), ends = []; /* a new point comes out of the first one, and swings */ if (there < shown) shown = there; else if (there > shown && board.sz[shown]) board.pluck(shown++, 10);
    for (let i = T.length - 1; i >= 0; i--) { const q = T[i]; if (q.wait > 0) { q.wait -= dt; busy = true; } else if (q.u !== q.to) { q.u = calm.matches ? q.to : clamp(q.u + Math.sign(q.to - q.u) * dt / (q.to ? .5 : .32)); busy = true; if (q.u === 1) for (const v of q.v) board.pluck(v, 9); } if (q.glow) { q.glow = follow(q.glow, 0, dt, 7, .02); busy = true; } if (!q.to && !q.u) T.splice(i, 1); }
    if (full && T.every(q => q.u === 1)) { full = false; board.ripple(T.length ? T[T.length - 1].v[2] : 0); } for (const [k, x] of G) { const to = x.keep ? 1 : 0; if (x.k !== to) { x.k = follow(x.k, to, dt, 12, .01); busy = true; } if (!x.k && !to) G.delete(k); }
    return { pos, count: there, n: bn.x, fill: .26, busy, ends, ghosts: [...G.values()], tris: T.map(q => { if (q.u === 1) return { ...q, k: 1, a: q.v.map(pos) }; const p = thread(q.way.map(v => spot(pos(v))), swing(q.u)); if (q.u && q.to) ends.push([p[2], 1]); return { ...q, k: q.u ? 1 : 0, p }; }) };
  } }), bp = new Pins(board, $('#bpins'), place);
  board.test = t => H.some(h => S3.key(h.v) === S3.key(t)) ? { has: true } : { hit: S3.blocker(t, H.map(h => h.v)) };
  const store = Shell.store, best = () => +store.get('s3-best-' + n) || 0, mini = () => S3_MINIMA.find(m => m.n === n);
  for (const m of S3_MINIMA) if (m.n >= 5 && m.n <= 10) { const b = document.createElement('button'); b.type = 'button'; b.textContent = m.n; b.dataset.n = m.n; b.setAttribute('aria-label', m.n + ' points'); b.onclick = () => start(m.n); $('#sizes').append(b); }
  const reset = () => { board.pick([]); bp.mark([]); };
  function start(k) { n = k; H = []; reset(); bp.set(n); Shell.press($('#sizes'), $(`#sizes [data-n="${n}"]`)); paint(['Fill {0} points. The proof does it with {1}.', n, 3 * n - 8]); }
  /* what is drawn follows the list H: new triangles open one after the other, the ones that left close */
  function paint(msg, landed) {
    const by = new Map(T.map(q => [q.id, q])), fresh = H.filter(h => !by.has(h.id)), gone = T.filter(q => q.to && !H.some(h => h.id === q.id)); gone.reverse().forEach((q, i) => { q.to = 0; q.wait = calm.matches || !q.u ? 0 : i * .03; });
    /* several at once are woven by one thread: each starts where the one before it ended, slowly at first */
    { const left = [...fresh]; let at = 0, wait = 0; while (left.length) { const h = left.splice(Math.max(0, left.findIndex(h => h.v.includes(at))), 1)[0], s = Math.max(0, h.v.indexOf(at)), way = h.way || [h.v[s], h.v[(s + 1) % 3], h.v[(s + 2) % 3]]; T.push({ ...h, way, u: landed ? 1 : 0, to: 1, wait: calm.matches ? 0 : wait, glow: landed ? .9 : 0 }); at = way[2]; wait += .06 + .24 * Math.exp(-(fresh.length - left.length) / 5); } }
    const f = S3.fits(n, H.map(h => h.v)), left = new Set(hint ? f.map(S3.key) : []); for (const [k, x] of G) x.keep = left.has(k); if (hint) for (const v of f) if (!G.has(S3.key(v))) G.set(S3.key(v), { v, k: 0, keep: true }); if (fresh.length) full = !f.length; else if (f.length) full = false; board.kick();
    count($('#gt'), H.length); count($('#gf'), f.length); $('#undo').disabled = $('#clear').disabled = !H.length;
    if (!f.length && !(H.demo && msg && msg.length)) {
      const k = H.length, m = mini().min; if (!H.demo && (!best() || k < best())) store.set('s3-best-' + n, k);
      msg = ['Full with {0}. ' + (k !== m ? 'The fewest possible is {1}.' : m < 3 * n - 8 ? 'That is the fewest possible, and it beats the {2} of the proof.' : 'That is the fewest possible.'), k, m, 3 * n - 8];
    }
    $('#gb').textContent = best() || '–'; if (msg) words($('#gsay'), ...msg);
  }
  function place(i) {
    let sel = board.sel; if (sel.length === 3) { board.pick([]); sel = []; }
    sel = sel.includes(i) ? sel.filter(v => v !== i) : [...sel, i]; bp.mark(sel); board.pick(sel); if (sel.length < 3) return;
    const t = [...sel].sort((a, b) => a - b), { has, hit } = board.test(t);
    if (has) { reset(); words($('#gsay'), 'Triangle {0} is already placed.', name(t)); return; }
    if (hit) { words($('#gsay'), 'Triangles {0} and {1} clash: they share point {2} and the opposite sides cross.', name(t), name(hit.s), hit.r + 1); return; }
    /* a pointer has already drawn it; a finger has not */
    const landed = board.hover === i && board.ends.length === 3; H = keep([...H, { id: 'g' + uid++, v: t, way: [...sel], c: H.length % 3 }]); reset(); paint([], landed);
  }
  /* a family that started from the shown answer never counts as the player's best */
  const keep = L => { L.demo = H.demo && L.length > 0; return L; };
  $('#undo').onclick = () => { reset(); H = keep(H.slice(0, -1)); paint([]); };
  $('#clear').onclick = () => { reset(); H = []; paint([]); };
  $('#hint').onclick = e => { hint = !hint; e.target.setAttribute('aria-pressed', hint); paint(); };
  $('#show').onclick = () => { reset(); H = mini().family.map((v, i) => ({ id: 'g' + uid++, v, c: i % 3 })); H.demo = true; paint(['A full circle with {0} triangles, the fewest possible for {1} points.', mini().min, n]); };

  const M = S3_MINIMA, cell = (tag, x, c = '') => `<${tag}${c && ` class="${c}"`}>${x}</${tag}>`;
  $('#mins').innerHTML = `<tr>${cell('th', 'Points')}${M.map(m => cell('td', m.n)).join('')}</tr><tr>${cell('th', 'Proof, 3n − 8')}${M.map(m => cell('td', 3 * m.n - 8)).join('')}</tr><tr>${cell('th', 'True minimum')}${M.map(m => cell('td', m.min, m.min < 3 * m.n - 8 ? 'now' : '')).join('')}</tr>`;

  Shell.tray($('#sizes')); reseed(); enter(0); measure(); q = goal; start(6);
  window.__home = { stage, board, S3, get q() { return q; }, get goal() { return goal; }, get woven() { return loom.t > loom.end + .8; } };
})();
