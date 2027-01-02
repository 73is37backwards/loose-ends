(function () {
  'use strict';
  const $ = s => document.querySelector(s), { tray, press, calm, put, words } = Shell, grid = $('#cards'), cards = [...grid.children], N = cards.length, el = (t, c, x) => { const e = document.createElement(t); if (c) e.className = c; if (x !== undefined) e.textContent = x; return e; };
  const decade = c => c.dataset.year ? c.dataset.year.slice(0, 3) + '0s' : 'Not recorded', year = c => +c.dataset.year || null;
  /* every surname, so that a question with several authors is found under each of them */
  const people = c => c.dataset.who.replace(/recorded by|and others|\(\d+\)/g, '').split(/[,;]/).map(s => s.trim()).filter(Boolean);
  const FACETS = [
    ['outcome', '', c => [c.dataset.outcome]],
    ['field', 'Field', c => [c.dataset.field].filter(Boolean)],
    ['decade', 'Period', c => [decade(c)]],
    ['who', 'Posed by', people],
    ['level', 'Proof', c => [c.dataset.level], ['Headline in Lean', 'Lean with published premises', 'Partly in Lean', 'Written proof and checks']],
    ['author', 'Result by', c => [c.dataset.author].filter(Boolean)],
    ['origin', 'Origin', c => [c.dataset.origin], ['New here', 'Goes beyond earlier answers', 'Own proof, not the first', 'Check of an earlier proof']],
    ['play', '', c => ['play' in c.dataset ? 'yes' : 'no']]
  ];
  const rank = c => ['Proved', 'Refuted', 'Partial'].indexOf(c.dataset.outcome);
  const SORT = { best: ['Best match', (a, b) => (hits ? hits.score.get(b.dataset.s) - hits.score.get(a.dataset.s) : 0) || (year(a) ?? 9999) - (year(b) ?? 9999)], old: ['Oldest first', (a, b) => (year(a) ?? 9999) - (year(b) ?? 9999)], new: ['Newest first', (a, b) => (year(b) ?? 0) - (year(a) ?? 0)], field: ['By field', (a, b) => !a.dataset.field - !b.dataset.field || a.dataset.field.localeCompare(b.dataset.field) || (year(a) ?? 9999) - (year(b) ?? 9999)], outcome: ['By outcome', (a, b) => rank(a) - rank(b) || (year(a) ?? 9999) - (year(b) ?? 9999)] };
  /* the bar stays at the top of the window, and what hangs from it with it. A menu longer than the window could then never be read to its end: while it is open, both move with the page */
  const loose = p => { const s = $('.bar').style; s.position = s.top = ''; if (!p || getComputedStyle(p).overflowY !== 'visible') return; const top = $('.bar').getBoundingClientRect().top; if (p.getBoundingClientRect().top + p.offsetHeight <= innerHeight || getComputedStyle($('.bar')).position !== 'sticky') return; s.position = 'relative'; s.top = top - $('.bar').getBoundingClientRect().top + 'px'; };
  let hits = null; const state = { q: '', sort: 'old', own: false }, vals = new Map(cards.map(c => [c, Object.fromEntries(FACETS.map(f => [f[0], f[2](c)]))])), opts = [], drops = [];
  for (const [k] of FACETS) state[k] = new Set();

  /* ---- menus ---- */
  function drop(label, cls) {
    const d = $('.drop.' + cls), b = d.firstElementChild, [t, n] = b.children, p = el('div', 'panel-d');
    const searchable = cls === 'who', menu = searchable ? el('div', 'who-options') : p;
    let search = null, searchWrap = null, searchOut = null, searchNone = null;
    if (searchable) {
      p.classList.add('who-panel');
      searchWrap = el('div', 'find who-find');
      searchWrap.innerHTML = '<svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="10" cy="10" r="7"/><path d="M15.4 15.4 22 22"/></svg><input class="who-search" type="search" placeholder="Filter names" aria-label="Filter names" autocomplete="off" autocapitalize="off" spellcheck="false"><output class="who-count"></output><button type="button" class="who-clear" aria-label="Clear filter"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M5 5 19 19M19 5 5 19"/></svg></button>';
      search = searchWrap.querySelector('input'); searchOut = searchWrap.querySelector('output');
      menu.id = 'who-options'; search.setAttribute('aria-controls', menu.id);
      searchNone = el('p', 'who-none', 'No matching name.'); searchNone.hidden = true;
      p.append(searchWrap, menu, searchNone);
      const filterNames = () => {
        const raw = search.value.trim(), q = Find.fold(raw);
        let shownN = 0;
        for (const x of menu.children) { const hide = !Find.fold(x.firstElementChild.textContent).includes(q); x.hidden = hide; if (!hide) shownN++; }
        searchWrap.classList.toggle('some', !!raw);
        searchOut.textContent = raw ? shownN + ' found' : '';
        searchNone.hidden = !raw || shownN > 0;
        loose(p);
      };
      search.addEventListener('input', filterNames);
      // The search changes only the menu, not the catalogue or its shareable filter state.
      search.addEventListener('search', filterNames);
      search.addEventListener('keydown', e => {
        if (e.key !== 'Enter' || e.isComposing) return;
        const L = [...menu.querySelectorAll('.opt:not([hidden])')];
        if (!L.length) return;
        e.preventDefault();
        const q = Find.fold(search.value.trim());
        const exact = L.find(x => Find.fold(x.firstElementChild.textContent) === q);
        (exact || L[0]).click();
      });
      searchWrap.querySelector('button').addEventListener('click', () => { put(search, ''); filterNames(); search.focus({ preventScroll: true }); });
    }
    menu.setAttribute('role', 'menu'); menu.setAttribute('aria-label', label); d.append(p);
    const o = { d, b, n, p, menu, t, open(v, focus) {
      if (v) { drops.forEach(x => x !== o && x.open(false)); hideTip(); }
      else if (!p.classList.contains('open')) return;
      b.setAttribute('aria-expanded', v); p.classList.toggle('open', v);
      if (!v && search) { put(search, ''); searchWrap.classList.remove('some'); searchOut.textContent = ''; searchNone.hidden = true; for (const x of menu.children) x.hidden = false; }
      loose(v && p.classList.contains('wide') ? p : null);
      if (v) { const r = b.getBoundingClientRect(), low = r.bottom + 8 + p.offsetHeight + 16 - innerHeight; if (low > 0) scrollBy({ top: Math.min(low, r.top - 76), behavior: calm.matches ? 'auto' : 'smooth' }); }
      if (v && focus) enter(30);
    } };
    const visible = () => [...menu.querySelectorAll('.opt:not([hidden])')];
    /* a menu that is still opening cannot take the focus: try again in the next frame, not after a guessed time */
    const enter = k => { const x = search || visible()[0]; if (!x) return; x.focus({ preventScroll: true }); if (document.activeElement !== x && k && p.classList.contains('open')) requestAnimationFrame(() => enter(k - 1)); };
    b.onclick = e => o.open(!p.classList.contains('open'), e.detail === 0);
    d.addEventListener('keydown', e => {
      const L = visible(), i = L.indexOf(document.activeElement);
      if ((e.key === 'ArrowDown' || e.key === 'ArrowUp') && p.classList.contains('open') && L.length) {
        e.preventDefault(); L[i < 0 ? (e.key === 'ArrowDown' ? 0 : L.length - 1) : (i + (e.key === 'ArrowDown' ? 1 : L.length - 1)) % L.length].focus();
      } else if (e.key === 'ArrowDown' && i < 0 && !p.classList.contains('open')) { e.preventDefault(); o.open(true, true); }
    });
    d.addEventListener('focusout', e => { if (e.relatedTarget && !d.contains(e.relatedTarget)) o.open(false); });
    drops.push(o); return o;
  }
  /* on the window: in Safari a button pressed with the mouse does not get the focus */
  addEventListener('keydown', e => { const o = e.key === 'Escape' && drops.find(d => d.p.classList.contains('open')); if (o) { o.open(false); o.b.focus(); } });
  addEventListener('pointerdown', e => { if (!e.target.closest('.drop')) drops.forEach(d => d.open(false)); });
  for (const [k, title, , fixed] of FACETS) {
    if (!title) continue; const n = {}; cards.forEach(c => vals.get(c)[k].forEach(v => n[v] = (n[v] || 0) + 1));
    const all = fixed || Object.keys(n).sort(k === 'decade' ? (a, b) => (a > b) - (a < b) : (a, b) => n[b] - n[a] || a.localeCompare(b)), o = drop(title, k); o.k = k; if (all.length > 24) { o.p.classList.add('wide'); if (all.length > 119) o.p.classList.add('long'); for (const c of [6, 4, 2]) o.p.style.setProperty('--r' + c, Math.ceil(all.length / c)); }
    for (const v of all) {
      const b = el('button', 'opt'), c = el('span', 'c'); b.type = 'button'; b.setAttribute('role', 'menuitemcheckbox'); c.translate = false; { const s = el('span', '', v); if (k === 'who') s.translate = false; b.append(s, c); } if (k === 'field') { const i = el('i'); i.style.setProperty('--sw', `var(--${v.split(' ')[0].toLowerCase()})`); b.prepend(i); }
      b.onclick = () => { state[k].has(v) ? state[k].delete(v) : state[k].add(v); apply(); }; o.menu.append(b); opts.push({ k, v, b, c });
    }
  }
  /* on a phone the filters open under a button; it is open when somebody comes with some of them chosen */
  const more = $('#more'), open = v => { more.setAttribute('aria-expanded', v); if (!v) drops.forEach(d => d !== sorter && d.open(false)); }; more.onclick = () => open(more.getAttribute('aria-expanded') !== 'true');
  const sorter = drop('Oldest first', 'right'); sorter.p.setAttribute('aria-label', 'Order'); for (const k in SORT) { const b = el('button', 'opt'); b.type = 'button'; b.dataset.k = k; b.setAttribute('role', 'menuitemradio'); b.append(el('span', '', SORT[k][0])); b.onclick = () => { state.own = k !== 'best'; state.sort = state.own ? k : 'old'; sorter.open(false); sorter.b.focus(); apply(); }; sorter.p.append(b); }
  /* the button keeps the width of its longest label */
  { const w = Object.values(SORT).map(s => { sorter.t.textContent = s[0]; return sorter.t.offsetWidth; }); sorter.t.style.minWidth = Math.max(...w) + 'px'; }

  /* a menu starts under its button, but never leaves the page */
  const fit = () => { const end = Math.min(document.documentElement.clientWidth - 16, $('.tools').getBoundingClientRect().right), L = drops.filter(o => o.p.offsetParent === o.d); for (const o of L) o.p.style.marginLeft = ''; const by = L.map(o => end - o.d.getBoundingClientRect().left - o.p.offsetLeft - o.p.offsetWidth); L.forEach((o, i) => { if (by[i] < 0) o.p.style.marginLeft = by[i] + 'px'; }); };
  new ResizeObserver(fit).observe($('.tools')); document.fonts.ready.then(fit);

  /* ---- the tray of beads: one per problem, up when it matches, interactive preview & jump ---- */
  const COL = { Proved: 'leaf', Refuted: 'red', Partial: 'sun' }, base = [...cards], lift = base.map(() => 0), want = base.map(() => 1), speed = base.map(() => 0);
  const beadWrap = $('.beads'), beadEl = $('#beads'), beadTip = el('div', 'bead-tip');
  beadTip.setAttribute('aria-hidden', 'true');
  const tipPic = el('img', 'bead-tip-pic'), tipBody = el('div', 'bead-tip-body'), tipMeta = el('span', 'bead-tip-meta'), tipMark = el('span', 'mark'), tipSub = el('span'), tipQ = el('span', 'bead-tip-q'), tipBy = el('span', 'bead-tip-by');
  tipPic.alt = ''; tipPic.decoding = 'async';
  tipMeta.append(tipMark, tipSub); tipBody.append(tipMeta, tipQ, tipBy); beadTip.append(tipPic, tipBody); beadWrap.append(beadTip);
  let hot = -1, cardHot = -1, lastHot = -1, beadGeom = null, tipRaf = 0;
  const cardIndex = new Map(base.map((c, i) => [c, i]));
  const pop = base.map(() => 0), popV = base.map(() => 0);
  const hideTip = () => {
    cancelAnimationFrame(tipRaf);
    if (hot === -1 && !beadTip.classList.contains('open')) return;
    hot = -1; beadEl.style.cursor = ''; beadTip.classList.remove('open', 'live'); beads.wake();
  };
  const beadPos = i => {
    const { cols, d, x0, y0 } = beadGeom;
    return [x0 + (i % cols) * d, y0 + Math.floor(i / cols) * d];
  };
  const showTip = i => {
    const c = base[i], [cx, cy] = beadPos(i), r = beadGeom.d * .42, wasOpen = beadTip.classList.contains('open');
    if (i !== lastHot) {
      lastHot = i;
      beadTip.style.setProperty('--t', c.style.getPropertyValue('--t'));
      const img = [...c.querySelectorAll('.pic img')].find(m => getComputedStyle(m).display !== 'none');
      if (img && tipPic.src !== img.src) tipPic.src = img.src;
      tipMark.className = 'mark ' + c.dataset.outcome.toLowerCase();
      tipSub.textContent = [c.dataset.outcome, c.dataset.year, c.dataset.field].filter(Boolean).join(' · ');
      tipQ.textContent = c.querySelector('.q').textContent;
      const who = c.dataset.who.split(';')[0].trim();
      tipBy.textContent = [who, c.dataset.level].filter(Boolean).join(' · ');
    }
    const W = beadWrap.clientWidth, tw = beadTip.offsetWidth, th = beadTip.offsetHeight;
    const bx = Math.max(0, Math.min(W - tw, Math.round(cx - tw / 2)));
    const rect = beadWrap.getBoundingClientRect();
    const above = cy - r - 12 - th;
    const below = rect.top + above < 8;
    const by = below ? Math.round(cy + r + 12) : Math.round(above);
    const ax = Math.max(12, Math.min(tw - 12, Math.round(cx - bx)));
    beadTip.classList.toggle('below', below);
    beadTip.style.setProperty('--ax', ax + 'px');
    beadTip.style.transform = `translate(${bx}px, ${by}px)`;
    if (!wasOpen) {
      beadTip.offsetWidth;
      beadTip.classList.add('open');
      cancelAnimationFrame(tipRaf);
      tipRaf = requestAnimationFrame(() => { if (beadTip.classList.contains('open')) beadTip.classList.add('live'); });
    }
  };
  const hitBead = e => {
    /* untested: before the first drawing */ if (!beadGeom) return -1;
    const rect = beadEl.getBoundingClientRect(), x = e.clientX - rect.left, y = e.clientY - rect.top;
    const { cols, d, x0, y0 } = beadGeom;
    const col = Math.round((x - x0) / d), row = Math.round((y - y0) / d);
    const i = row * cols + col;
    if (col < 0 || col >= cols || row < 0 || i >= N || !want[i]) return -1;
    const cx = x0 + col * d, cy = y0 + row * d;
    return Math.hypot(x - cx, y - cy) <= d * .48 ? i : -1;
  };
  const beads = new Flat(beadEl, (g, w, h, t, dt) => {
    const rows = +getComputedStyle(beadWrap).getPropertyValue('--r'), cols = Math.ceil(N / rows), d = w / (cols - 1 + .84), x0 = d * .42, y0 = x0;
    beadGeom = { cols, d, x0, y0 };
    let busy = false;
    for (let i = 0; i < N; i++) {
      const pt = i === hot || i === cardHot ? 1 : 0;
      if (calm.matches) { lift[i] = want[i]; speed[i] = 0; pop[i] = pt; popV[i] = 0; }
      else {
        speed[i] += ((want[i] - lift[i]) * 190 - speed[i] * 17) * dt; lift[i] += speed[i] * dt;
        if (Math.abs(want[i] - lift[i]) + Math.abs(speed[i]) > .004) busy = true; else { lift[i] = want[i]; speed[i] = 0; }
        popV[i] += ((pt - pop[i]) * 360 - popV[i] * 26) * dt; pop[i] += popV[i] * dt;
        if (Math.abs(pt - pop[i]) + Math.abs(popV[i]) > .004) busy = true; else { pop[i] = pt; popV[i] = 0; }
      }
      const k = Math.max(0, lift[i]), b = Math.max(0, pop[i]), p = [x0 + (i % cols) * d, y0 + Math.floor(i / cols) * d];
      const baseR = d * (.09 + .29 * k), rad = baseR * (1 - .18 * b);
      g.globalAlpha = .3 + .7 * Math.min(1, k);
      Flat.dot(g, p, rad, Flat.P[COL[base[i].dataset.outcome]]);
      if (b > .04) {
        g.globalAlpha = Math.min(1, b);
        g.strokeStyle = Flat.P.ink; g.lineWidth = 2;
        g.beginPath(); g.arc(p[0], p[1], Math.min(d * .41 - 1, baseR + 1.5), 0, Flat.TAU); g.stroke();
      }
    }
    g.globalAlpha = 1; return busy;
  });
  beadEl.addEventListener('pointermove', e => {
    if (!Flat.moved() || e.pointerType !== 'mouse') return;
    const i = hitBead(e);
    if (i === hot) return;
    if (i < 0) return hideTip();
    hot = i; beadEl.style.cursor = 'pointer';
    showTip(i);
    beads.wake();
  });
  Shell.onTheme(() => { lastHot = -1; });
  /* a finger that is lifted leaves too, and its click comes after that: the label has to wait for the second touch */
  beadEl.addEventListener('pointerleave', e => { if (e.pointerType === 'mouse') hideTip(); });
  beadEl.addEventListener('click', e => {
    const i = hitBead(e);
    if (i < 0) return hideTip();
    const touch = e.pointerType === 'touch' || e.pointerType === 'pen';
    if (touch && hot !== i) { hot = i; showTip(i); beads.wake(); return; }
    const url = base[i].href;
    if (e.metaKey || e.ctrlKey || e.shiftKey) window.open(url, '_blank');
    else location.href = url;
  });
  beadEl.addEventListener('auxclick', e => { if (e.button !== 1) return; const i = hitBead(e); if (i >= 0) window.open(base[i].href, '_blank'); });
  addEventListener('scroll', hideTip, { passive: true });
  addEventListener('pointerdown', e => { if (hot >= 0 && !beadWrap.contains(e.target)) hideTip(); });
  grid.addEventListener('pointerover', e => {
    if (!Flat.moved() || e.pointerType !== 'mouse') return;
    const c = e.target.closest('.card'), i = c ? cardIndex.get(c) : -1;
    const nextHot = i >= 0 && want[i] ? i : -1;
    if (nextHot !== cardHot) { cardHot = nextHot; beads.wake(); }
  });
  grid.addEventListener('pointerleave', () => { if (cardHot !== -1) { cardHot = -1; beads.wake(); } });

  /* ---- pictures on their way before they are needed ----
     A picture takes longer to arrive than to be reached by a reader who jumps, so once the page has loaded the others follow, the nearest first, a few at a time and
     after everything else. What is on the screen does not wait for them: the browser asks for it by itself. Who saves data, or has a slow line, gets only that */
  const AHEAD = 120, LANES = 24, sent = new WeakSet(); let queue = [], flying = 0;
  const line = navigator.connection, thin = () => !!line && (line.saveData || /2g|3g/.test(line.effectiveType));
  function send() {
    while (flying < LANES && queue.length) {
      const i = queue.shift(); if (sent.has(i)) continue; sent.add(i); if (i.complete) continue;      /* here already, or it failed: then nobody would say that it has ended */
      const end = () => { i.removeEventListener('load', end); i.removeEventListener('error', end); flying--; send(); };
      flying++; i.addEventListener('load', end); i.addEventListener('error', end); i.fetchPriority = 'low'; i.loading = 'eager';
    }
  }
  function plan() {
    if (document.readyState !== 'complete' || thin()) return;
    const at = Math.max(0, shown.findIndex(c => c.getBoundingClientRect().bottom > 0)), on = new Set(shown), far = new Map(shown.map((c, i) => [c, i < at ? at - i : i - at]));
    queue = [...shown].sort((a, b) => far.get(a) - far.get(b)).concat(base.filter(c => !on.has(c))).slice(0, AHEAD).map(c => c.querySelector(Shell.isDark() ? '.pic .dark' : '.pic .light')).filter(i => !sent.has(i)); send();
  }
  addEventListener('load', () => setTimeout(plan)); addEventListener('scrollend', plan); Shell.onTheme(plan);

  /* ---- filtering, with every card gliding to its new place ---- */
  /* the search reads every README. They come when somebody goes to the search; until then it knows what the cards say */
  let ix = Find.index(Object.fromEntries(cards.map(c => [c.dataset.s, { q: c.querySelector('.q').textContent, who: c.dataset.who, author: c.dataset.author, field: c.dataset.field, year: c.dataset.year, outcome: c.dataset.outcome, title: c.querySelector('.by').textContent }]))), full = false, asked = false;
  const read = () => { if (asked) return; asked = true; fetch($('#all').dataset.texts).then(r => r.json()).then(t => { ix = Find.index(t); full = true; if (state.q) apply(); }).catch(() => { asked = false; }); };
  const by = new Map(cards.map(c => { const e = c.querySelector('.by'); return [c, [e, e.textContent]]; })), marks = !!(window.CSS && CSS.highlights && window.Highlight);
  /* a card that is there for something it does not show says what, in the place of its year and names. The words that were found are marked */
  function tell(list) {
    const on = new Set(list);
    for (const c of cards) { const [e, t] = by.get(c), w = hits && full && on.has(c) ? Find.why(ix, hits, c.dataset.s, c.querySelector('.q').textContent + ' ' + t + ' ' + c.dataset.outcome) : null, x = w ? w[0] + ': ' + w[1] : t; if (e.textContent !== x) { e.textContent = x; e.classList.toggle('why', !!w); }
    }
  }
  /* after the cards are in their places: moving a card would lose its marks */
  function mark(list) {
    if (!marks) return; const L = []; if (hits) for (const c of list) for (const n of [c.querySelector('.q'), by.get(c)[0]]) { const T = n.firstChild; if (T) for (const m of Find.fold(T.data).matchAll(Find.WORD)) if (hits.found.has(Find.key(m[0]))) { const r = new Range(); r.setStart(T, m.index); r.setEnd(T, m.index + m[0].length); L.push(r); } }
    if (L.length) CSS.highlights.set('found', new Highlight(...L)); else CSS.highlights.delete('found');
  }
  const ok = (c, skip) => (!hits || hits.score.has(c.dataset.s)) && FACETS.every(([k]) => k === skip || !state[k].size || vals.get(c)[k].some(v => state[k].has(v)));
  const ease = 'cubic-bezier(.2,.9,.25,1)', moves = new Map(); let shown = cards.slice();
  function arrange(list, animate) {
    const same = list.length === shown.length && list.every((c, i) => c === shown[i]); if (same) return;
    const tall = innerHeight, box = c => c.getBoundingClientRect(), near = r => r.bottom > -100 && r.top < tall + 100, old = animate ? new Map(shown.map(c => [c, box(c)])) : null, was = new Set(shown), will = new Set(list), g0 = animate ? grid.getBoundingClientRect() : 0;
    for (const m of moves.values()) m.cancel(); moves.clear(); grid.querySelectorAll('.ghost').forEach(x => x.remove());
    for (const c of cards) c.hidden = !will.has(c); grid.append(...list); shown = list; setTimeout(plan);
    /* a short list must not leave the reader below it */
    const bar = $('.bar'), stuck = getComputedStyle(bar).position === 'sticky' ? bar.offsetHeight : 0, top = $('#results').getBoundingClientRect().top; if (top < stuck - 1) scrollTo({ top: scrollY + top - stuck, behavior: 'instant' });
    if (!animate) return; const play = (c, k, o) => { const m = c.animate(k, { easing: ease, ...o }); moves.set(c, m); m.onfinish = () => moves.delete(c); };
    let i = 0; for (const c of list) { const b = box(c); if (was.has(c)) { const a = old.get(c); if (near(a) || near(b)) { const dx = a.left - b.left, dy = Math.max(-tall, Math.min(tall, a.top - b.top)); if (dx || dy) play(c, [{ transform: `translate(${dx}px,${dy}px)` }, { transform: 'none' }], { duration: 520 }); } } else if (near(b)) play(c, [{ opacity: 0, transform: 'translateY(26px) scale(.94)' }, { opacity: 1, transform: 'none' }], { duration: 460, delay: Math.min(i++, 12) * 22, fill: 'backwards' }); }
    const g = grid.getBoundingClientRect(); for (const [c, a] of old) if (!will.has(c) && near(a)) { const x = el('div', 'ghost'), src = [...c.querySelectorAll('img')].find(m => getComputedStyle(m).display !== 'none'), cp = src.cloneNode(); x.setAttribute('aria-hidden', 'true'); x.style.cssText = `position:absolute;pointer-events:none;left:${a.left - g0.left}px;top:${a.top - g.top}px;width:${a.width}px`; cp.loading = 'eager'; cp.decoding = 'sync'; x.append(cp); grid.append(x); x.animate([{ opacity: 1, transform: 'none' }, { opacity: 0, transform: 'scale(.82)' }], { duration: 240, easing: 'ease-in', fill: 'forwards' }).onfinish = () => x.remove(); }
  }
  /* the address follows the search, but not on every key: Safari refuses more than a hundred changes in a few seconds */
  let address = null, soon = 0; const save = () => { clearTimeout(soon); if (address === null) return; try { history.replaceState(null, '', address); address = null; } catch { soon = setTimeout(save, 2000); } }; addEventListener('pagehide', save); addEventListener('click', save, true);
  function apply(animate = true, write = true) {
    hits = state.q ? Find.query(ix, state.q) : null; const order = hits && !state.own ? 'best' : state.sort;
    const list = base.filter(c => ok(c)).sort(SORT[order][1]), n = list.length, active = !!state.q || FACETS.some(([k]) => state[k].size), set = new Set(list);
    /* how many cards each choice would leave: every card is looked at once per menu, however many choices the menu has */
    const tally = {}; for (const d of drops) if (d.k) { const T = tally[d.k] = new Map(); for (const c of cards) if (ok(c, d.k)) for (const v of vals.get(c)[d.k]) T.set(v, (T.get(v) || 0) + 1); }
    for (const o of opts) { const m = tally[o.k].get(o.v) || 0, on = state[o.k].has(o.v); o.c.textContent = o.k === 'who' && m < 2 ? '' : m; o.b.setAttribute('aria-checked', on); o.b.classList.toggle('zero', !m && !on); }
    for (const d of drops) if (d.k) { const m = state[d.k].size; if (m) d.n.textContent = m; d.n.classList.toggle('on', m > 0); d.b.setAttribute('aria-label', FACETS.find(f => f[0] === d.k)[1] + (m ? `, ${m} chosen` : '')); }
    { const m = FACETS.reduce((a, [k]) => a + (k === 'outcome' ? 0 : state[k].size), 0), b = more.children[1]; if (m) b.textContent = m; b.classList.toggle('on', m > 0); more.setAttribute('aria-label', 'Filters' + (m ? `, ${m} chosen` : '')); }
    sorter.t.textContent = SORT[order][0]; sorter.p.querySelectorAll('.opt').forEach(b => b.setAttribute('aria-checked', b.dataset.k === order)); sorter.p.querySelector('[data-k=best]').hidden = !hits;
    const one = [...state.outcome][0] || ''; press($('#outcome'), $(`#outcome [data-v="${one}"]`)); $('.find').classList.toggle('some', !!state.q); $('#play').setAttribute('aria-pressed', state.play.has('yes'));
    { const e = $('#count'); if (!active) words(e, '{0} problems', N); else if (hits && hits.some && n) words(e, n === 1 ? '{0} problem with some of the words' : '{0} problems with some of the words', n); else if (hits && hits.meant.length && n) words(e, '{0} of {1} problems for “{2}”', n, N, hits.meant.map(m => m[1]).join(' ')); else words(e, '{0} of {1} problems', n, N); }
    if (!n) { if (hits && !hits.list.length) words($('#none p'), 'Nothing found for “{0}”.', state.q); else words($('#none p'), 'No problem matches all of this.'); } $('#reset').hidden = !active; $('#none').hidden = n > 0;
    base.forEach((c, i) => want[i] = set.has(c) ? 1 : 0); if (hot >= 0 && !want[hot]) hideTip(); if (cardHot >= 0 && !want[cardHot]) cardHot = -1; beads.wake();
    tell(list); arrange(list, animate && !calm.matches); mark(list);
    if (write) { const p = new URLSearchParams(); if (state.q) p.set('q', state.q); if (state.own && (hits || state.sort !== 'old')) p.set('sort', state.sort); for (const [k] of FACETS) if (state[k].size) p.set(k, [...state[k]].join('~')); address = p.size ? '?' + p : location.pathname; clearTimeout(soon); soon = setTimeout(save, 200); }
  }
  const type = v => { state.q = v; put($('#q'), v); }, clear = () => { type(''); for (const [k] of FACETS) state[k].clear(); apply(); };
  tray($('#outcome')); $('#outcome').onclick = e => { const b = e.target.closest('button'); if (!b) return; state.outcome.clear(); if (b.dataset.v) state.outcome.add(b.dataset.v); apply(); };
  const p = new URLSearchParams(location.search); type(p.get('q') || ''); if (SORT[p.get('sort')]) { state.sort = p.get('sort'); state.own = true; } for (const [k] of FACETS) (p.get(k) || '').split('~').filter(Boolean).forEach(v => {
    // Older shared catalogue links used this label before scope was explicit.
    state[k].add(k === 'level' && v === 'Fully in Lean' ? 'Headline in Lean' : v);
  });
  $('#play').onclick = () => { state.play.has('yes') ? state.play.clear() : state.play.add('yes'); apply(); };
  /* Enter or the down arrow goes to the first card; Escape clears or blurs the field */
  $('#q').onfocus = $('.find').onpointerenter = read; $('#q').onkeydown = e => {
    if (e.key === 'Escape') { e.preventDefault(); if (state.q) { type(''); apply(); } else $('#q').blur(); }
    else if ((e.key === 'Enter' || e.key === 'ArrowDown') && !e.isComposing && shown.length) { e.preventDefault(); shown[0].focus({ preventScroll: true }); shown[0].scrollIntoView({ block: 'nearest', behavior: calm.matches ? 'auto' : 'smooth' }); }
  };
  $('#q').oninput = e => { read(); state.q = e.target.value.trim(); apply(); }; $('#wipe').onclick = () => { type(''); $('#q').focus(); apply(); }; $('#reset').onclick = $('#reset2').onclick = clear;
  addEventListener('keydown', e => { if (e.key === '/' && !/INPUT|TEXTAREA/.test(document.activeElement.tagName)) { e.preventDefault(); $('#q').focus(); } });
  if (FACETS.some(([k]) => k !== 'outcome' && state[k].size)) open(true); apply(false, false); if (state.q) read();
})();
