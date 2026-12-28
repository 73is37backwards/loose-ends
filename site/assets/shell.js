/* Shared by every page: theme, sliding trays, and the object at the top of a problem. */
(function () {
  'use strict';
  const root = document.documentElement, $$ = (s, r = document) => [...r.querySelectorAll(s)], calm = matchMedia('(prefers-reduced-motion: reduce)');
  const store = { get: k => { try { return localStorage.getItem(k); } catch { return null; } }, set: (k, v) => { try { localStorage.setItem(k, v); } catch { /* private mode */ } } };

  /* Chrome leaves an empty space after every root with the mathematical font of macOS: measured once, then taken away */
  { const q = document.querySelector('msqrt'); if (q) { const gap = (q.getBoundingClientRect().right - q.lastElementChild.getBoundingClientRect().right) / parseFloat(getComputedStyle(q).fontSize); if (gap > .15) root.style.setProperty('--root', -gap + .03 + 'em'); } }

  /* A random experience is an explicit action, never a surprise behind the home link. */
  for (const b of $$('.random')) {
    const all = b.dataset.rooms.split(' ').filter(Boolean);
    const page = location.pathname.split('/').pop().replace('.html', '');
    if (all.includes(page)) store.set('last', page);
    const draw = () => {
      const last = store.get('last'), other = all.filter(x => x !== last && x !== page);
      const choices = other.length ? other : all.filter(x => x !== page);
      if (choices.length) b.href = choices[Math.floor(Math.random() * choices.length)] + '.html';
    };
    draw(); addEventListener('pageshow', draw);
  }
  /* Remember the actual experience, not a random choice that was never visited. */
  if (document.querySelector('.nav nav [aria-current=page][href$="experiences.html"]') && !document.querySelector('.random')) {
    const page = location.pathname.split('/').pop().replace('.html', '');
    if (page !== 'experiences') store.set('last', page);
  }

  /* ---- trays ---- */
  function slide(t, live = true) {
    const b = t.querySelector('[aria-pressed=true]'), k = t.querySelector('.thumb'); if (!b || !k) return;
    /* to the fraction of a pixel: a whole number leaves an edge of what is under it */ const B = b.getBoundingClientRect(), T = t.getBoundingClientRect(), w = B.width + 'px', x = `translate(${B.left - T.left}px)`; /* on its way there already */ if (k.style.width === w && k.style.transform === x) return; t.classList.toggle('live', !!(live && t.seen)); k.style.width = w; k.style.transform = x; t.classList.add('set');
  }
  /* the mark moves only once the page has been seen; before that it is put in its place */
  const trayed = new ResizeObserver(L => L.forEach(e => { slide(e.target, false); e.target.seen = true; }));
  function tray(t) { if (!t.querySelector('.thumb')) { const k = document.createElement('span'); k.className = 'thumb'; t.prepend(k); } trayed.observe(t); slide(t, false); }
  const press = (t, b) => { $$('button', t).forEach(x => x.setAttribute('aria-pressed', x === b)); slide(t); };

  /* ---- theme: follows the system until a choice is made ---- */
  const listeners = [], theme = document.querySelector('.theme'), current = () => root.dataset.theme || 'auto';
  const repaint = () => { if (v) v.still(true); listeners.forEach(f => f()); };
  if (theme) {
    const sync = () => press(theme, theme.querySelector(`[data-t=${current()}]`)); tray(theme); sync();
    theme.addEventListener('click', e => {
      const b = e.target.closest('button'); if (!b) return; let t = b.dataset.t;
      if (innerWidth <= 760) t = { auto: 'light', light: 'dark', dark: 'auto' }[t];
      const go = () => { t === 'auto' ? delete root.dataset.theme : root.dataset.theme = t; store.set('theme', t); sync(); repaint(); };
      if (document.startViewTransition && !calm.matches) { const v = document.startViewTransition(go); v.ready.catch(() => {}); v.finished.catch(() => {}); } else go();
    });
  }
  matchMedia('(prefers-color-scheme: dark)').addEventListener('change', repaint);
  /* a page that comes back from memory takes the theme chosen in the meantime */
  addEventListener('pageshow', e => { if (!e.persisted) return; const t = store.get('theme') || 'auto'; if (t === current()) return; t === 'auto' ? delete root.dataset.theme : root.dataset.theme = t; if (theme) press(theme, theme.querySelector(`[data-t=${t}]`)); repaint(); });

  /* ---- the object of a problem. The page opens with a picture of it; the 3D code is loaded when somebody reaches for it, and
     only stays if the machine draws it with ease. The first frame is the same as the picture. ---- */
  const box = document.querySelector('.obj[data-code]'), code = box ? box.dataset.code.split(' ').map(x => new URL(x, location.href).href) : []; let v = null, state = 0, keyYaw = 0, keyPitch = 0;
  if (box) {
    const load = src => new Promise((ok, no) => { const s = document.createElement('script'); s.src = src; s.onload = ok; s.onerror = no; document.head.append(s); }), frame = () => new Promise(r => requestAnimationFrame(r));
    const bring = async () => {
      if (state) return; state = 1;
      try {
        for (const x of code) await load(x); if (!Solid.ok) throw 0; const c = document.createElement('canvas'), css = getComputedStyle(box); box.append(c);
        const w = new Solid.View(c, OBJ[box.dataset.o].make, { dpr: 1.6, map: 1024, wide: true, sway: .35, lift: .14, zoom: .86, pan: () => -css.getPropertyValue('--pan') }); for (let i = 0; i < 4; i++) { w.still(false, true); await frame(); }
        const cost = () => { w.still(false, true); Solid.sync(); const t = performance.now(); w.still(false, true); Solid.sync(); return performance.now() - t; }; if (cost() > 14) { w.taps = 1; w.o.dpr = 1.25; if (cost() > 24) throw 0; }
        v = w; state = 2; box.classList.add('live'); if (at) look(); if (keyYaw || keyPitch) turnKeys(); if (turned) { v.grasp(); v.ty += turned; if (p) { p[2] = v.ty - turned; p[3] = v.tp; } }
        let was = 0; new ResizeObserver(() => { if (was) v.still(false); was = 1; }).observe(c);
      } catch { state = -1; box.classList.add('fixed'); const help = document.getElementById('object-help'); if (help) help.textContent = 'Still picture on this device.'; const c = box.querySelector('canvas'); if (c) c.remove(); }
    };
    /* turn it by dragging; it stays where it is left and swings a little on release */
    let p = null, at = null, turned = 0, seen = null; const lim = x => Math.max(.04 - v.scene.cam.pitch, Math.min(1.5 - v.scene.cam.pitch, x));
    function turnKeys() {
      if (!v) return;
      v.grasp(); v.ty += keyYaw; v.tp = lim(v.tp + keyPitch);
      keyYaw = keyPitch = 0; v.wake();
    }
    box.addEventListener('keydown', e => {
      if (!['ArrowLeft', 'ArrowRight', 'ArrowUp', 'ArrowDown'].includes(e.key) || state < 0) return;
      e.preventDefault();
      keyYaw += e.key === 'ArrowLeft' ? -.24 : e.key === 'ArrowRight' ? .24 : 0;
      keyPitch += e.key === 'ArrowUp' ? -.16 : e.key === 'ArrowDown' ? .16 : 0;
      if (v) turnKeys(); else bring();
    });
    /* it looks at the pointer, wherever it is in the box. One that lies flat opens only for a pointer on the figure, not for one that passes over the words */
    const look = () => { const r = box.getBoundingClientRect(), y = (at[1] - r.top) / r.height * 2 - 1; if (!v.scene.open) return v.aim(1 - (at[0] - r.left) / r.width * 2, y); const reach = Math.min(r.width / 2, r.height * .7), x = (at[0] - r.left - r.width * (1 + +getComputedStyle(box).getPropertyValue('--pan')) / 2) / reach; Math.abs(x) < 1 ? v.aim(-x, y) : v.rest(); };
    box.addEventListener('pointerdown', e => { if (e.pointerType === 'mouse' && e.button) return; bring(); p = [e.clientX, e.clientY, v ? v.ty : 0, v ? v.tp : 0, e.clientX, 0]; box.setPointerCapture(e.pointerId); });
    box.addEventListener('pointermove', e => {
      if (p) { const y = p[2] - (e.clientX - p[0]) * .009; p[5] = e.clientX - p[4]; p[4] = e.clientX; if (!v) turned = y; else { if (!v.held) { v.grasp(); p[2] = v.ty; p[3] = v.tp; p[0] = e.clientX; p[1] = e.clientY; return; } v.ty = y; v.tp = e.pointerType === 'touch' ? p[3] : lim(p[3] + (e.clientY - p[1]) * .006); v.wake(); } return; }
      if (e.pointerType !== 'mouse') return; at = [e.clientX, e.clientY];
      /* a page that scrolls under a still pointer does not count */
      if (!state) { if (!seen) seen = [e.clientX, e.clientY]; else if (Math.hypot(e.clientX - seen[0], e.clientY - seen[1]) > 12) bring(); } else if (v && !v.held) look();
    });
    for (const t of ['pointerup', 'pointercancel']) box.addEventListener(t, e => { if (p && v) { if (t === 'pointerup' && e.pointerType === 'touch' && !v.held) v.grasp(); else v.ty -= p[5] * .03; } p = null; });
    box.addEventListener('pointerleave', () => { seen = at = null; if (v && !v.held) v.rest(); });
    addEventListener('load', () => setTimeout(() => { for (const href of code) document.head.append(Object.assign(document.createElement('link'), { rel: 'prefetch', as: 'script', href })); }, 1200));
  }
  /* a page that comes back must say in its fields what it shows. Safari returns every field with autocomplete="off" to the value in
     its attribute, so the attribute always holds the present value: fields written by a script go through put */
  const put = (e, v) => { e.value = v; e.defaultValue = e.value; };
  addEventListener('input', e => { if (e.target.matches('input')) e.target.defaultValue = e.target.value; }, true);
  /* a number that runs to its new value */
  const runs = new WeakMap();
  function count(e, to) { const from = +e.textContent, t0 = performance.now(), me = {}; runs.set(e, me); if (calm.matches || !(from >= 0) || from === to || e.textContent === '') { e.textContent = to; return; } (function go(t) { if (runs.get(e) !== me) return; const u = Math.min(1, Math.max(0, (t - t0) / 320)); e.textContent = Math.round(from + (to - from) * (1 - (1 - u) ** 3)); if (u < 1) requestAnimationFrame(go); })(t0 + 16); }
  /* a sentence that changes while somebody plays. It is written once, with a place for every number, and stays in the page: from then on only
     the numbers change, and they are not for translators. The translator of a browser answers late: if a sentence were written again each time,
     the words of an old one would land on it. words(e, 'It has {0} points.', 7); without a text, nothing is said */
  const said = new WeakMap();
  /* the spaces beside a number stand alone: a translator drops those at the end of its piece */
  const compose = x => { x.e.textContent = ''; x.places = 0; x.text.split(/( ?)\{(\d)\}( ?)/).forEach((p, i) => { if (i % 4 !== 2) return p && x.e.append(p); const b = document.createElement('span'); b.translate = false; b.dataset.i = p; x.e.append(b); x.places++; }); };
  /* Edge empties the places, and another may lose one: the numbers go back, and a sentence without its places is written again and left as it is */
  const fill = x => { if (!x) return; const L = () => x.e.querySelectorAll('[data-i]'); if (L().length !== x.places) { compose(x); x.e.translate = false; } for (const b of L()) { const w = '' + x.v[b.dataset.i]; if (b.textContent !== w) b.textContent = w; } };
  function words(e, text, ...v) {
    let S = said.get(e); if (!S) { said.set(e, S = { all: new Map(), now: null }); e.textContent = ''; new MutationObserver(() => fill(S.now)).observe(e, { subtree: true, childList: true, characterData: true }); }
    let x = null; if (text) { x = S.all.get(text); if (!x) { x = { e: document.createElement('span'), text }; compose(x); S.all.set(text, x); e.append(x.e); } x.v = v; fill(x); }
    if (x !== S.now) { if (S.now) S.now.e.hidden = true; if (x) x.e.hidden = false; S.now = x; }
  }
  window.Shell = { count, words, put, tray, press, store, calm, isDark: () => (root.dataset.theme || (matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light')) === 'dark', onTheme: f => listeners.push(f) };
})();

// Native buttons work with touch, keyboard and screen readers. Read the
// original text from the code node, never translated button/label content.
document.addEventListener('click', async event => {
  const button = event.target.closest('.copy-code');
  if (!button) return;
  const block = button.closest('.code-block'), code = block.querySelector('pre code');
  const status = block.querySelector('.copy-status');
  status.textContent = '';
  let copied = false;
  try { await navigator.clipboard.writeText(code.textContent); copied = true; }
  catch {
    const area = document.createElement('textarea');
    area.value = code.textContent; area.readOnly = true;
    area.style.position = 'fixed'; area.style.opacity = '0';
    document.body.append(area); area.select();
    try { copied = document.execCommand('copy'); } catch {}
    area.remove(); button.focus();
  }
  if (!copied) {
    const selection = window.getSelection(), range = document.createRange();
    range.selectNodeContents(code); selection.removeAllRanges(); selection.addRange(range);
  }
  status.textContent = copied ? 'Copied' : 'Code selected. Use your copy command.';
});
