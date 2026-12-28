/* The pieces of a proof as text: what each one says in Lean, where a name leads, and the line of its file. Read from assets/t/, which build.py writes from the Lean files. */
(function (root) {
  'use strict';
  const make = (tag, cls, text) => { const e = document.createElement(tag); if (cls) e.className = cls; if (text !== undefined) e.textContent = text; return e; };
  const short = n => n.split('.').pop(), load = async url => { const r = await fetch(url); if (!r.ok) throw Error(r.status); return r.json(); };
  /* a long name may break after a point or a low line */
  const named = (e, n) => { e.textContent = ''; e.translate = false; n.split(/(?<=[._])/).forEach((x, i) => { if (i) e.append(make('wbr')); e.append(x); }); return e; };
  /* the code from a to b, with a button on every name that leads somewhere */
  function code(D, i, a, b, go) {
    const p = D.all[i], c = make('code'); let at = a;
    for (const [x, n, to] of p.x) { if (x < at || x + n > b) continue; c.append(p.c.slice(at, x)); const w = make('button', D.all[to].k === 'theorem' ? 'nm' : 'nm def', p.c.slice(x, x + n)); w.type = 'button'; w.dataset.to = to; w.addEventListener('click', () => go(to)); c.append(w); at = x + n; }
    c.append(p.c.slice(at, b)); return c;
  }
  /* what a piece says, its proof when somebody asks for it, and its place on GitHub */
  function show(box, D, i, go) {
    const p = D.all[i], pre = make('pre', 'lean'); pre.translate = false; pre.tabIndex = 0; if (p.v.length) pre.append(make('span', 'soft', p.v.join('\n') + '\n')); const whole = p.k !== 'theorem' || p.s >= p.c.length; pre.append(code(D, i, 0, whole ? p.c.length : p.s, go)); box.replaceChildren(pre);
    const row = make('div', 'row'), src = make('a', 'src', 'See it on GitHub'); src.href = D.at + D.files[p.f] + '#L' + p.l;
    if (!whole) {
      const b = make('button', 'btn line', 'Read its proof'), fold = make('div', 'fold'), inner = make('div'); b.type = 'button'; b.setAttribute('aria-expanded', false); inner.inert = true; fold.append(inner); box.append(fold); row.append(b);
      b.addEventListener('click', () => { const on = b.getAttribute('aria-expanded') !== 'true'; if (on && !inner.firstChild) { const q = make('pre', 'lean'); q.translate = false; q.tabIndex = 0; q.append(code(D, i, p.s, p.c.length, go)); q.firstChild.firstChild.textContent = q.firstChild.firstChild.textContent.trimStart(); inner.append(q); void fold.offsetHeight; } b.setAttribute('aria-expanded', on); b.textContent = on ? 'Hide its proof' : 'Read its proof'; inner.inert = !on; fold.classList.toggle('open', on); });
    }
    row.append(src); box.append(row);
  }
  root.Proof = { load, show, short, named, make };
})(window);
