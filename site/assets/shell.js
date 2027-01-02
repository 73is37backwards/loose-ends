/* Shared by every page: theme, sliding trays and controls. */
(function () {
  'use strict';
  const root = document.documentElement, $$ = (s, r = document) => [...r.querySelectorAll(s)], calm = matchMedia('(prefers-reduced-motion: reduce)');
  addEventListener('keydown', e => { if (e.key === 'Tab') e.preventDefault(); });
  const store = { get: k => { try { return localStorage.getItem(k); } catch { /* untested: private mode */ return null; } }, set: (k, v) => { try { localStorage.setItem(k, v); } catch { /* private mode */ } } };

  /* Chrome leaves an empty space after a low root with the mathematical font of macOS, and none after a tall one: measured, then taken away where it is */
  { const gap = q => (q.getBoundingClientRect().right - q.lastElementChild.getBoundingClientRect().right) / parseFloat(getComputedStyle(q).fontSize); for (const [q, g] of $$('msqrt').map(q => [q, gap(q)])) if (g > .15) q.style.marginRight = -g + .03 + 'em'; }

  /* ---- trays. The columns of a table are one too: then all says what can be chosen, and one what is ---- */
  function slide(t, live = true) {
    const b = t.querySelector(t.one), k = t.querySelector('.thumb'); if (!b || !k) return;
    const btns = $$(t.all, t), sync = () => btns.forEach(x => x.classList.toggle('on', x === b));
    /* to the fraction of a pixel: a whole number leaves an edge of what is under it */
    const B = b.getBoundingClientRect(), T = t.getBoundingClientRect(), w = B.width + 'px', x = `translate(${B.left - T.left}px)`;
    if (t._af) { cancelAnimationFrame(t._af); t._af = 0; }
    if (!B.width || !live || !t.seen || calm.matches || (k.style.width === w && k.style.transform === x)) {
      t.classList.toggle('live', false); k.style.width = w; k.style.transform = x; t.classList.add('set'); sync(); return;
    }
    t.classList.add('live'); k.style.width = w; k.style.transform = x; t.classList.add('set');
    const t0 = performance.now();
    const tick = now => {
      const K = k.getBoundingClientRect();
      let settled = true;
      for (const el of btns) {
        if (el !== b && !el.classList.contains('on')) continue;
        const R = el.getBoundingClientRect(), cov = R.width ? Math.max(0, Math.min(R.right, K.right) - Math.max(R.left, K.left)) / R.width : 0;
        if (el === b) { if (cov >= .72) el.classList.add('on'); else settled = false; }
        else { if (cov < .45) el.classList.remove('on'); else settled = false; }
      }
      if (settled || now - t0 > 640) { t._af = 0; sync(); } else t._af = requestAnimationFrame(tick);
    };
    t._af = requestAnimationFrame(tick);
  }
  /* the mark moves only once the page has been seen; before that it is put in its place */
  const trayed = new ResizeObserver(L => L.forEach(e => { slide(e.target, false); e.target.seen = true; }));
  function tray(t, all = 'button', one = '[aria-pressed=true]') { t.all = all; t.one = one; if (!t.querySelector('.thumb')) { const k = document.createElement('span'); k.className = 'thumb'; t.prepend(k); } trayed.observe(t); slide(t, false); }
  const press = (t, b) => { $$('button', t).forEach(x => x.setAttribute('aria-pressed', x === b)); slide(t); };

  /* ---- theme: follows the system until a choice is made ---- */
  const listeners = [], theme = document.querySelector('.theme'), current = () => root.dataset.theme || 'auto';
  const repaint = () => listeners.forEach(f => f());
  if (theme) {
    const sync = () => press(theme, theme.querySelector(`[data-t=${current()}]`)); tray(theme); sync();
    theme.addEventListener('click', e => {
      const b = e.target.closest('button'); if (!b) return; let t = b.dataset.t;
      if (innerWidth <= 760) t = { auto: 'light', light: 'dark', dark: 'auto' }[t];
      const go = () => { t === 'auto' ? delete root.dataset.theme : root.dataset.theme = t; store.set('theme', t); sync(); repaint(); };
      if (document.startViewTransition && !calm.matches) { const v = document.startViewTransition(go); v.ready.catch(() => {}); v.finished.catch(() => {}); } else go();
    });
  }
  /* a hand that comes near the themes sends for the pictures of the other one that would be on the screen, so that they are there when it chooses */
  theme?.addEventListener('pointerenter', () => { for (const i of $$('img.light[loading=lazy],img.dark[loading=lazy]')) { if (i.offsetWidth) continue; const r = i.parentElement.getBoundingClientRect(); if (r.width && r.bottom > 0 && r.top < innerHeight) i.loading = 'eager'; } });
  matchMedia('(prefers-color-scheme: dark)').addEventListener('change', repaint);
  /* a page that comes back from memory takes the theme chosen in the meantime */
  addEventListener('pageshow', e => { if (!e.persisted) return; const t = store.get('theme') || 'auto'; if (t === current()) return; t === 'auto' ? delete root.dataset.theme : root.dataset.theme = t; if (theme) press(theme, theme.querySelector(`[data-t=${t}]`)); repaint(); });

  /* a page that comes back must say in its fields what it shows. Safari returns every field with autocomplete="off" to the value in
     its attribute, so the attribute always holds the present value: fields written by a script go through put */
  const put = (e, v) => { e.value = v; e.defaultValue = e.value; };
  addEventListener('input', e => { if (e.target.matches('input')) e.target.defaultValue = e.target.value; }, true);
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
  window.Shell = { words, put, tray, press, calm, isDark: () => (root.dataset.theme || (matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light')) === 'dark', onTheme: f => listeners.push(f) };
})();
