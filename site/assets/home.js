(function () {
  'use strict';
  const $ = s => document.querySelector(s), $$ = s => [...document.querySelectorAll(s)], { clamp, ease, mix, follow } = Flat, { win, open, turn } = Stage;
  const N = 24, fmt = x => x.toLocaleString('en-US'), name = t => t.map(v => v + 1).join('–'), calm = Shell.calm, count = Shell.count;

  /* ---- the story: the scroll chooses the scene, and the drawing goes there ---- */
  const SCENES = ['hero', 'rule', 'chaos', 'chaos2', 'fan', 'sweep', 'grow'], FILL = [.07, .07, .07, .07, .86, .3, .86], TINT = ['analysis', 'number', 'analysis', 'combinatorics', 'graph', 'number', 'algebra'];
  const still = i => i / N, FAN = Stage.fan(N), RULE = [{ id: 'x1', v: [0, 6, 15], c: 0, fill: .82 }, { id: 'x2', v: [0, 9, 18], c: 1, fill: .82 }], CLASH = S3.clash(RULE[0].v, RULE[1].v);
  let seed = 44, chaos = [], before = [], z = 0, q = 0, pace = 0, goal = 0, nu = N, want = N, scene = 0, sweeping = 0;

  /* a full circle in random order. Two neighbours never share most of their triangles, so that each point shows its own. */
  function reseed() {
    let F; const deg = v => F.filter(t => t.includes(v)).length; do F = S3.randomFull(N, ++seed); while (Array.from({ length: N }, (_, v) => v).some(v => { const u = (v + 1) % N, a = Math.min(deg(v), deg(u)); return a < 7 || F.filter(t => t.includes(v) && t.includes(u)).length > .62 * a; }));
    const L = F.map(v => { const g = Math.min(v[1] - v[0], v[2] - v[1], N - v[2] + v[0]); return { id: 'R' + S3.key(v), v, c: g === 1 ? 0 : g < 4 ? 1 : 2, a: v.map(still) }; }), used = new Set(), pairs = [];
    /* every triangle of the fan takes the nearest random one, which becomes it by sliding its corners along the rim */
    for (const f of FAN.tris) { let best = null, cost = 9; for (const x of L) if (!used.has(x)) for (let r = 0; r < 3; r++) { const d = f.a.reduce((s, b, i) => s + Math.abs(turn(x.a[(i + r) % 3], b)), 0); if (d < cost) { cost = d; best = [x, r]; } } used.add(best[0]); pairs.push({ ...best[0], c2: f.c, from: [0, 1, 2].map(i => best[0].a[(i + best[1]) % 3]), by: f.a.map((b, i) => turn(best[0].a[(i + best[1]) % 3], b)) }); }
    before = chaos; chaos = [...L.filter(x => !used.has(x)).sort((a, b) => b.c - a.c), ...pairs]; z = 0; $$('[data-chaos]').forEach(e => count(e, chaos.length));
  }
  /* the way to another scene: it starts and ends gently and keeps its speed when the goal changes, so it never jumps, stops or overshoots */
  function travel(dt) {
    if (calm.matches) { q = goal; pace = 0; return; } const W = 8.5, x = q - goal, a = (pace + W * x) * dt, e = Math.exp(-W * dt), to = (x + a) * e;
    if (Math.abs(to) < .004 && Math.abs(pace) < .1 || to * x < 0) { q = goal; pace = 0; } else { q = goal + to; pace = (pace - W * a) * e; }
  }
  function model(t, dt) {
    let busy = false; if (z < 1) { z = calm.matches ? 1 : Math.min(1, z + dt / 1.1); busy = true; if (z === 1) before = []; }
    travel(dt); if (q !== goal) busy = true; nu = follow(nu, want, dt, 14, .004); if (nu !== want && q > 5) busy = true;
    const now = Math.round(q); if (now !== scene) enter(now);
    const k = Math.min(5, Math.floor(q)), e = q - k, fill = mix(FILL[k], FILL[k + 1], ease(e)), M = chaos.length;
    if (k > 3) { const F = q <= 5 ? FAN : Stage.fan(mix(N, nu, ease(e))); return { ...F, fill, busy }; }
    /* sixteen of the 24 points slide into the other eight, and back */
    const r = k === 0 ? e : k === 1 ? 1 - e : 0, g = ease(r), pos = v => (v + (v % 3 === 1 ? -g : v % 3 === 2 ? g : 0)) / N, fade = k === 0 ? i => 1 - win(e, i, M) : k === 1 ? i => win(e, i, M) : null, tris = [];
    if (z < 1 && k < 3) before.forEach((x, i) => { const u = (1 - win(z, i, before.length)) * (fade ? fade(i) : 1); if (u > .002) tris.push({ ...x, id: 'o' + x.id, a: open(x.v, pos, u) }); });
    chaos.forEach((x, i) => {
      if (k === 3) { const u = win(e, i, M, .5); tris.push(x.by ? { ...x, m: u, a: x.from.map((a, j) => a + x.by[j] * u) } : { ...x, a: open(x.v, still, 1 - u) }); return; }
      const u = (z < 1 ? win(z, i, M) : 1) * (fade ? fade(i) : 1); if (u > .002) tris.push(u >= 1 ? x : { ...x, a: open(x.v, pos, u) });
    });
    if (r > .3) for (const x of RULE) tris.push({ ...x, a: open(x.v, pos, ease((r - .3) / .5)) });
    return { pos, count: N, n: mix(N, 8, g), step: r === 1 ? 3 : 1, fill, tris, busy, clash: r > .7 ? [CLASH, clamp((r - .7) / .3)] : null };
  }
  const legend = $$('.legend button'), drop = () => { sweeping++; stage.marks = []; stage.trace = null; $('#bar').style.transform = 'scaleX(0)'; };
  const stage = new Stage($('#stage'), { glass: true, touch: true, model }), pins = new Pins(stage, $('#pins'), pick), have = new Set(FAN.tris.map(f => S3.key(f.v))), F24 = FAN.tris.map(f => f.v);
  stage.test = t => have.has(S3.key(t)) ? { has: true } : { hit: S3.blocker(t, F24) };
  function enter(s) { scene = s; drop(); stage.part = legend.indexOf(document.activeElement); stage.pick([]); pins.set(SCENES[s] === 'sweep' ? N : 0); pins.mark([]); $('#say').textContent = ''; $('.stick').style.setProperty('--t', `var(--${TINT[s]})`); }

  /* a scene gives way when the scroll is 6 tenths of the way to the next one, in either direction. Between 4 and 6 tenths nothing
     changes, so that small touches around the border do not start anything. What starts is always finished. */
  const steps = $$('.step'); let tops = [];
  const measure = () => { tops = steps.map(e => e.getBoundingClientRect().top + scrollY); look(); };
  function look() { const y = scrollY; let i = 0; while (i < tops.length - 1 && y >= tops[i + 1]) i++; const f = i < tops.length - 1 ? clamp((y - tops[i]) / (tops[i + 1] - tops[i])) : 0; const at = i + f; while (at > goal + .6) goal++; while (at < goal - .6) goal--; if (goal !== q) stage.kick(); }
  addEventListener('scroll', look, { passive: true }); new ResizeObserver(measure).observe($('.steps')); addEventListener('resize', measure);
  $('#again').onclick = () => { reseed(); stage.kick(); };
  /* pointing at a line of the legend shows only its triangles */
  legend.forEach((b, i) => { const set = v => () => { stage.part = v; stage.kick(); }; b.onpointerenter = b.onfocus = b.onclick = set(i); b.onpointerleave = b.onblur = set(-1); });

  /* pick three points on the full circle */
  function pick(i) {
    drop(); let sel = stage.sel.length === 3 ? [] : stage.sel; if (stage.sel.length === 3) stage.pick([]);
    sel = sel.includes(i) ? sel.filter(v => v !== i) : [...sel, i]; pins.mark(sel); stage.pick(sel);
    if (sel.length < 3) { $('#say').textContent = sel.length === 1 ? 'Pick two more points.' : sel.length ? 'Pick one more point.' : ''; return; }
    const t = [...sel].sort((a, b) => a - b), { has, hit } = stage.test(t);
    $('#say').textContent = has ? `Triangle ${name(t)} is already there. Try another.` : `Triangle ${name(t)} clashes with ${name(hit.s)}. They share point ${hit.r + 1}, and the opposite sides cross.`;
  }
  /* every missing triangle leaves a red dot where it crosses one that is there */
  const meet = h => { const [a, b, c, d] = [...h.p, ...h.q].map(i => Flat.on(0, 0, i / N, 1)), D = (b[0] - a[0]) * (d[1] - c[1]) - (b[1] - a[1]) * (d[0] - c[0]), k = ((c[0] - a[0]) * (d[1] - c[1]) - (c[1] - a[1]) * (d[0] - c[0])) / D; return [mix(a[0], b[0], k), mix(a[1], b[1], k)]; };
  $('#sweep').onclick = () => {
    const miss = S3.triples(N).filter(t => !have.has(S3.key(t))), seen = new Set(); drop(); stage.pick([]); pins.mark([]);
    const me = sweeping, T = calm.matches ? 0 : 4500, t0 = performance.now(); let done = 0, fit = 0; $('#say').textContent = '';
    (function run(now) {
      if (sweeping !== me || SCENES[scene] !== 'sweep') return;
      const upto = T ? Math.min(miss.length, Math.ceil(miss.length * clamp((now - t0) / T))) : miss.length;
      for (; done < upto; done++) { const hit = S3.blocker(miss[done], F24); if (!hit) { fit++; continue; } const k = [...hit.p, ...hit.q].join(); if (!seen.has(k)) { seen.add(k); stage.marks.push(meet(hit)); } }
      stage.trace = done < miss.length ? miss[Math.max(0, done - 1)] : null; stage.kick(); $('#bar').style.transform = `scaleX(${done / miss.length})`;
      if (done < miss.length) requestAnimationFrame(run); else $('#say').textContent = `${fmt(done)} tested. ${fit} fit. Each red dot is a crossing that stopped one. This checks 24 points; the proof covers every number of points.`;
    })(t0);
  };
  const LX = n => 8 + (Math.log10(n) - Math.log10(5)) / (6 - Math.log10(5)) * 424, LY = v => 116 - v * 28;
  { let d = ''; for (let i = 0; i <= 60; i++) { const n = 5 * Math.pow(2e5, i / 60); d += (i ? 'L' : 'M') + LX(n).toFixed(1) + ' ' + LY(3 - 8 / n).toFixed(1); } $('#curve').setAttribute('d', d); }
  $('#n').oninput = e => { const n = want = +e.target.value; $('#rn').textContent = n; $('#rt').textContent = 3 * n - 8; $('#rp').textContent = ((3 * n - 8) / n).toFixed(2); $('#here').setAttribute('transform', `translate(${LX(n)} ${LY(3 - 8 / n)})`); stage.kick(); };
  $('#n').oninput({ target: $('#n') });

  /* ---- game ---- */
  let n = 6, bn = 6, H = [], hint = false, uid = 0; const T = [], G = new Map();
  const board = new Stage($('#board'), { labels: true, rim: .8, model: (t, dt) => {
    let busy = false; bn = follow(bn, n, dt, 11, .004); if (bn !== n) busy = true; const pos = i => Math.min(1, i / bn);
    for (let i = T.length - 1; i >= 0; i--) { const q = T[i]; if (q.wait > 0) { q.wait -= dt; busy = true; } else if (q.u !== q.to) { q.u = calm.matches ? q.to : clamp(q.u + Math.sign(q.to - q.u) * dt / .42); busy = true; } if (q.glow) { q.glow = follow(q.glow, 0, dt, 7, .02); busy = true; } if (!q.to && !q.u) T.splice(i, 1); }
    for (const [k, x] of G) { const to = x.keep ? 1 : 0; if (x.k !== to) { x.k = follow(x.k, to, dt, 12, .01); busy = true; } if (!x.k && !to) G.delete(k); }
    return { pos, count: Math.ceil(bn - 1e-6), n: bn, fill: .26, busy, ghosts: [...G.values()], tris: T.map(q => ({ ...q, k: q.u ? 1 : 0, a: open(q.v, pos, ease(q.u)) })) };
  } }), bp = new Pins(board, $('#bpins'), place);
  board.test = t => H.some(h => S3.key(h.v) === S3.key(t)) ? { has: true } : { hit: S3.blocker(t, H.map(h => h.v)) };
  const store = Shell.store, best = () => +store.get('s3-best-' + n) || 0, mini = () => S3_MINIMA.find(m => m.n === n);
  for (const m of S3_MINIMA) if (m.n >= 5 && m.n <= 10) { const b = document.createElement('button'); b.type = 'button'; b.textContent = m.n; b.dataset.n = m.n; b.setAttribute('aria-label', m.n + ' points'); b.onclick = () => start(m.n); $('#sizes').append(b); }
  const reset = () => { board.pick([]); bp.mark([]); };
  function start(k) { n = k; H = []; reset(); bp.set(n); Shell.press($('#sizes'), $(`#sizes [data-n="${n}"]`)); paint(`Fill ${n} points. The proof does it with ${3 * n - 8}.`); }
  /* what is drawn follows the list H: new triangles open one after the other, the ones that left close */
  function paint(msg, landed) {
    const by = new Map(T.map(q => [q.id, q])), fresh = H.filter(h => !by.has(h.id)); for (const q of T) if (!H.some(h => h.id === q.id)) { q.to = 0; q.wait = 0; }
    fresh.forEach((h, i) => T.push({ ...h, u: landed ? 1 : 0, to: 1, wait: calm.matches ? 0 : i * .05, glow: landed ? .9 : 0 }));
    const f = S3.fits(n, H.map(h => h.v)), left = new Set(hint ? f.map(S3.key) : []); for (const [k, x] of G) x.keep = left.has(k); if (hint) for (const v of f) if (!G.has(S3.key(v))) G.set(S3.key(v), { v, k: 0, keep: true }); board.kick();
    count($('#gt'), H.length); count($('#gf'), f.length); $('#undo').disabled = $('#clear').disabled = !H.length;
    if (!f.length && !(H.demo && msg)) {
      const k = H.length, m = mini().min; if (!H.demo && (!best() || k < best())) store.set('s3-best-' + n, k);
      msg = `Full with ${k}. ` + (k === m ? (m < 3 * n - 8 ? `That is the fewest possible, and it beats the ${3 * n - 8} of the proof.` : 'That is the fewest possible.') : `The fewest possible is ${m}.`);
    }
    $('#gb').textContent = best() || '–'; if (msg !== undefined) $('#gsay').textContent = msg;
  }
  function place(i) {
    let sel = board.sel; if (sel.length === 3) { board.pick([]); sel = []; }
    sel = sel.includes(i) ? sel.filter(v => v !== i) : [...sel, i]; bp.mark(sel); board.pick(sel); if (sel.length < 3) return;
    const t = [...sel].sort((a, b) => a - b), { has, hit } = board.test(t);
    if (has) { reset(); $('#gsay').textContent = `Triangle ${name(t)} is already placed.`; return; }
    if (hit) { $('#gsay').textContent = `${name(t)} clashes with ${name(hit.s)}. They share point ${hit.r + 1}, and the opposite sides cross.`; return; }
    /* a pointer has already drawn it; a finger has not */
    const landed = board.hover === i && board.ends.length === 3; H = keep([...H, { id: 'g' + uid++, v: t, c: H.length % 3 }]); reset(); paint('', landed);
  }
  /* a family that started from the shown answer never counts as the player's best */
  const keep = L => { L.demo = H.demo && L.length > 0; return L; };
  $('#undo').onclick = () => { reset(); H = keep(H.slice(0, -1)); paint(''); };
  $('#clear').onclick = () => { reset(); H = []; paint(''); };
  $('#hint').onclick = e => { hint = !hint; e.target.setAttribute('aria-pressed', hint); paint(); };
  $('#show').onclick = () => { reset(); H = mini().family.map((v, i) => ({ id: 'g' + uid++, v, c: i % 3 })); H.demo = true; paint(`A full circle with ${mini().min} triangles, the fewest possible for ${n} points.`); };

  const M = S3_MINIMA, cell = (tag, x, c = '') => `<${tag}${c && ` class="${c}"`}>${x}</${tag}>`;
  $('#mins').innerHTML = `<caption class="sr">Fewest triangles for small circles</caption><tr>${cell('th', 'Points')}${M.map(m => cell('td', m.n)).join('')}</tr><tr>${cell('th', 'Proof, 3n − 8')}${M.map(m => cell('td', 3 * m.n - 8)).join('')}</tr><tr>${cell('th', 'True minimum')}${M.map(m => cell('td', m.min, m.min < 3 * m.n - 8 ? 'now' : '')).join('')}</tr>`;

  /* line numbers live in one place, checked by site/tests */
  const LEAN = { exists_saturated_fan: 258, linear_lower_bound: 248, refutes_logarithmic_lower_bound: 287 };
  $$('[data-lean]').forEach(a => a.href = 'https://github.com/73is37backwards/loose-ends/blob/main/problems/oneill_spiro_s3/lean/main.lean#L' + LEAN[a.dataset.lean]);

  Shell.tray($('#sizes')); reseed(); enter(0); measure(); q = goal; start(6);
  window.__home = { stage, board, S3, get q() { return q; }, get goal() { return goal; }, get scene() { return SCENES[scene]; } };
})();
