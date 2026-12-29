/* The circle of the S3 pages: points on the rim and triangles between them. It draws what `model(t, dt)` says is there now:
   { pos: point -> place on the rim (0..1), count, n, fill, tris: [{ id, v: points, way, a: places, c, c2, m, k, u, stylus }], busy, clash, step, dotAlpha, dotScale }. */
(function (root) {
  'use strict';
  const { P, TAU, clamp, ease, out, mix, on, dot, line, poly, blend, follow, spring } = Flat, calm = Shell.calm, PART = ['blue', 'sun', 'red'], GAP = 9;
  /* the short way round from a to b; the share of e that belongs to item i of n, one after the other */
  const turn = (a, b) => ((b - a) % 1 + 1.5) % 1 - .5, win = (e, i, n, s = .7) => ease(e * (1 + s) - s * i / Math.max(1, n - 1));
  const quint = u => { u = clamp(u); return u * u * u * (u * (6 * u - 15) + 10); };
  const { thread, swing } = Flat, spot = a => on(0, 0, a, 1);
  /* the 3n-8 family for any real n: the newest point slides out of point 1, and its triangles open with it. Gold, then blue rays, then red. */
  const fans = new Map(), base = n => { if (!fans.has(n)) fans.set(n, S3.fan(n).sort((a, b) => [1, 0, 2][a.part] - [1, 0, 2][b.part])); return fans.get(n); };
  function fan(nu) { const n = Math.max(3, Math.ceil(nu - 1e-6)), pos = i => Math.min(1, i / nu); return { pos, count: n, n: nu, tris: base(n).map(q => ({ id: q.id, v: q.t, c: q.part, k: 1, a: q.part === 2 ? [pos(q.t[0]), pos(q.t[1]), mix(pos(q.t[1]), pos(q.t[2]), clamp(nu - q.t[2]))] : q.t.map(pos) })) }; }

  function tracePerimeter(g, [a, b, c], p, stroke, width, alpha) {
    if (p <= .002 || alpha <= .002) return null;
    const d1 = Math.hypot(b[0] - a[0], b[1] - a[1]), d2 = Math.hypot(c[0] - b[0], c[1] - b[1]), d3 = Math.hypot(a[0] - c[0], a[1] - c[1]), tot = d1 + d2 + d3; if (tot < 1) return null;
    const s = clamp(p) * tot; let tip = a;
    g.strokeStyle = stroke; g.lineWidth = width; g.globalAlpha = alpha; g.beginPath(); g.moveTo(a[0], a[1]);
    if (s <= d1) { tip = [mix(a[0], b[0], s / d1), mix(a[1], b[1], s / d1)]; g.lineTo(tip[0], tip[1]); }
    else if (s <= d1 + d2) { const k = (s - d1) / d2; tip = [mix(b[0], c[0], k), mix(b[1], c[1], k)]; g.lineTo(b[0], b[1]); g.lineTo(tip[0], tip[1]); }
    else { const k = Math.min(1, (s - d1 - d2) / d3); tip = [mix(c[0], a[0], k), mix(c[1], a[1], k)]; g.lineTo(b[0], b[1]); g.lineTo(c[0], c[1]); if (k >= .999) g.closePath(); else g.lineTo(tip[0], tip[1]); }
    g.stroke(); return tip;
  }

  /* All the triangles in one order to the graphics card, under the 2D canvas. Safari needs up to a tenth of a second to paint 142 see-through
     triangles one by one. Each one is its fill and then its outline with round corners, exactly as a 2D canvas paints them.
     Degenerate/collinear triangles are guarded out before upload so the SDF never spikes or flickers. */
  class Glass {
    static on(el) { try { return new Glass(el); } catch { return null; } }
    constructor(el) {
      const c = this.c = document.createElement('canvas'), g = this.g = c.getContext('webgl2', { antialias: false, depth: false, stencil: false, failIfMajorPerformanceCaveat: true }); if (!g || Flat.slow(g)) throw 0;
      const p = this.p = g.createProgram(); for (const [t, s] of [[g.VERTEX_SHADER, `#version 300 es
in vec4 ab;in vec3 cw;in vec4 f;in vec4 s;uniform vec2 size;out vec2 P;flat out vec2 A,B,C;flat out vec3 X,Y,Z;flat out vec4 F,S;flat out float W;
vec2 n(vec2 u){return vec2(u.y,-u.x);}
void main(){vec2 a=ab.xy,b=ab.zw,c=cw.xy;if((b.x-a.x)*(c.y-a.y)<(b.y-a.y)*(c.x-a.x)){vec2 t=b;b=c;c=t;}
vec2 u=normalize(b-a),v=normalize(c-b),w=normalize(a-c);A=a;B=b;C=c;F=f;S=s;W=cw.z;X=vec3(n(u),-dot(n(u),a));Y=vec3(n(v),-dot(n(v),b));Z=vec3(n(w),-dot(n(w),c));
int k=gl_VertexID/2;vec2 q=k==0?a:k==1?b:c,i=k==0?w:k==1?u:v,o=k==0?u:k==1?v:w;float m=W+1.5;
P=q+m*(dot(i,o)>0.?(n(i)+n(o))/(1.+dot(n(i),n(o))):gl_VertexID%2==0?i+n(i):n(o)-o);gl_Position=vec4(P/size*vec2(2,-2)+vec2(-1,1),0,1);}`], [g.FRAGMENT_SHADER, `#version 300 es
precision highp float;in vec2 P;flat in vec2 A,B,C;flat in vec3 X,Y,Z;flat in vec4 F,S;flat in float W;out vec4 o;
float e(vec2 a,vec2 b){vec2 u=b-a,p=P-a;return length(p-u*clamp(dot(p,u)/max(dot(u,u),1e-6),0.,1.));}
void main(){vec3 p=vec3(P,1);float d=max(dot(X,p),max(dot(Y,p),dot(Z,p)));if(d>0.)d=min(e(A,B),min(e(B,C),e(C,A)));
float s=S.a*clamp(W+.5-abs(d),0.,1.),f=F.a*clamp(.5-d,0.,1.)*(1.-s);o=vec4(S.rgb*s+F.rgb*f,s+f);}`]]) { const h = g.createShader(t); g.shaderSource(h, s); g.compileShader(h); g.attachShader(p, h); }
      ['ab', 'cw', 'f', 's'].forEach((n, i) => g.bindAttribLocation(p, i, n)); g.linkProgram(p); if (!g.getProgramParameter(p, g.LINK_STATUS)) throw 0; g.useProgram(p); g.bindBuffer(g.ARRAY_BUFFER, g.createBuffer());
      let at = 0; [4, 3, 4, 4].forEach((n, i) => { g.enableVertexAttribArray(i); g.vertexAttribPointer(i, n, g.FLOAT, false, 60, at * 4); g.vertexAttribDivisor(i, 1); at += n; }); g.enable(g.BLEND); g.blendFunc(g.ONE, g.ONE_MINUS_SRC_ALPHA);
      this.size = g.getUniformLocation(p, 'size'); this.d = new Float32Array(15 * 256); this.was = new Float32Array(0); this.n = 0; /* it lies exactly under the 2D canvas, wherever that one is */ c.className = el.className + ' glass'; c.setAttribute('aria-hidden', 'true'); el.before(c); el.classList.add('onglass');
      c.addEventListener('webglcontextlost', () => { c.remove(); el.classList.remove('onglass'); this.lost(); });
    }
    start(el) { const { c, g } = this; this.n = 0; this.z = el.width / el.clientWidth || 1; if (c.width !== el.width || c.height !== el.height) { c.width = el.width; c.height = el.height; g.viewport(0, 0, c.width, c.height); g.uniform2f(this.size, c.width, c.height); this.was = new Float32Array(0); } }
    add([a, b, c], wide, fill, fa, edge, ea) {
      if (fa <= .002 && ea <= .002) return;
      const { z } = this, ax = a[0] * z, ay = a[1] * z, bx = b[0] * z, by = b[1] * z, cx = c[0] * z, cy = c[1] * z;
      if (Math.abs((bx - ax) * (cy - ay) - (by - ay) * (cx - ax)) < 2 || (bx - ax) ** 2 + (by - ay) ** 2 < 1 || (cx - bx) ** 2 + (cy - by) ** 2 < 1 || (ax - cx) ** 2 + (ay - cy) ** 2 < 1) return;
      const i = this.n++ * 15; if (i + 15 > this.d.length) { const d = new Float32Array(this.d.length * 2); d.set(this.d); this.d = d; }
      this.d.set([ax, ay, bx, by, cx, cy, wide * z / 2, fill[0] / 255, fill[1] / 255, fill[2] / 255, fa, edge[0] / 255, edge[1] / 255, edge[2] / 255, ea], i);
    }
    /* nothing is sent when nothing has changed */
    end() { const { g, was } = this, d = this.d.subarray(0, this.n * 15); if (d.length === was.length && d.every((x, i) => x === was[i])) return; this.was = d.slice(); g.bufferData(g.ARRAY_BUFFER, this.was, g.DYNAMIC_DRAW); g.clear(g.COLOR_BUFFER_BIT); if (this.n) g.drawArraysInstanced(g.TRIANGLE_FAN, 0, 6, this.n); }
  }

  class Stage {
    constructor(el, { model, glass = false, touch = false, labels = false, rim = .85 }) {
      Object.assign(this, { el, model, touch, labels, rim, most: rim, hover: -1, held: false, choose: null, part: -1, sel: [], ends: [], marks: [], trace: [], wave: null, test: null, on: new Map(), sz: [], gold: [], dim: 0, verdict: null, key: '', now: null });
      this.glass = glass ? Glass.on(el) : null; if (this.glass) this.glass.lost = () => { this.glass = null; this.kick(); };
      this.f = new Flat(el, (g, w, h, t, dt) => this.draw(g, w, h, t, dt), () => this.onsize && this.onsize());
      const box = el.parentElement; let from = null;
      box.addEventListener('pointermove', e => { if (e.pointerType === 'touch' ? touch && from !== null : Flat.moved()) this.peek(this.near(e)); });
      box.addEventListener('pointerdown', e => { if (e.pointerType === 'touch' && touch) { from = e.pointerId; this.peek(this.near(e)); } });
      for (const k of ['pointerup', 'pointercancel']) box.addEventListener(k, e => { if (e.pointerType === 'touch') { from = null; this.peek(-1); } });
      box.addEventListener('pointerleave', () => { this.press(false); this.peek(-1); });
      /* where points can be chosen, the one that grows under the pointer is the one that a click takes: both ask near() */
      box.addEventListener('pointerdown', e => { if (e.pointerType === 'mouse' && !e.button && this.choose) { this.peek(this.near(e)); this.press(this.hover >= 0); } }); addEventListener('pointerup', () => this.press(false));
      box.addEventListener('click', e => { if (!this.choose || e.target.closest('.pin')) return; const i = this.near(e); if (i >= 0) this.choose(i); }); document.fonts.ready.then(() => this.kick());
    }
    kick() { this.f.wake(); }
    peek(i) { if (i !== this.hover) { this.hover = i; this.kick(); } this.el.parentElement.style.cursor = this.choose && i >= 0 ? 'pointer' : ''; }
    /* a point that is touched swings a little, as a string that is plucked; and when the circle is full, a wave of them runs round it from a point */
    pluck(i, v = 12) { const s = this.sz[i]; if (s && !calm.matches) { s.v = Math.min(20, s.v + v); this.kick(); } }
    ripple(from = 0) { if (!calm.matches) { this.wave = { t: 0, from }; this.kick(); } }
    press(v) { if (v !== this.held) { this.held = v; this.kick(); } }
    near(e) { /* untested: a pointer that comes before the first drawing */ const m = this.now; if (!m) return -1; const r = this.el.getBoundingClientRect(), x = e.clientX - r.left - r.width / 2, y = e.clientY - r.top - r.height / 2, d = Math.hypot(x, y) / (r.width / 2); if (d < this.rim * (!this.choose ? .74 : m.n < 13 ? .4 : .62) || d > (this.choose ? 1.1 : 1)) return -1; const n = Math.round(m.n), s = m.step || 1; return Math.round((Math.atan2(x, -y) / TAU + 1) * n) % n * s; }
    pick(sel) { if (!sel.length) this.ends = []; this.sel = sel; this.kick(); }
    xy(a, r = 1) { return this.f.w ? on(this.f.w, this.f.h, a, this.f.w / 2 * this.rim * r) : null; }
    draw(g, w, h, t, dt) {
      const m = this.now = this.model(t, dt), r = Math.max(2.6, Math.min(w / 62, w * 1.1 / Math.max(m.n, 12) / 5)), size = Math.max(13, Math.min(17, w / 34));
      /* on a small screen the circle makes room for the number of a point with its ring */
      if (this.labels) this.rim = Math.min(this.most, 1 - 2 * (r * 2.3 + GAP + size * .86 + 2) / w);
      const R = w / 2 * this.rim, at = a => on(w, h, a, R), { pos, tris } = m; let busy = !!m.busy; g.lineJoin = 'round'; g.lineCap = 'round';
      /* resting on a point shows only its triangles; a point without any changes nothing */
      const chain = this.sel.slice(); if (this.sel.length && this.sel.length < 3 && this.hover >= 0 && !this.sel.includes(this.hover)) chain.push(this.hover);
      /* while the drawing changes, nothing is pointed at: its triangles do not have their place or their colour yet */
      const rests = m.rests !== false, focus = rests && this.touch && !chain.length && !this.trace.length && !this.marks.length && tris.some(q => q.v.includes(this.hover)) ? this.hover : -1, lit = rests && this.part >= 0 ? q => q.c === this.part : focus >= 0 ? q => q.v.includes(focus) : null, to = lit ? 1 : 0;
      this.dim = follow(this.dim, to, dt, 14); if (this.dim !== to) busy = true;
      const wide = Math.max(1, Math.min(2.2, w / 340 * Math.min(1, 26 / m.n) * 1.5));
      const G = this.glass, unit = p => [w / 2 + p[0] * R, h / 2 + p[1] * R], corners = q => q.p ? q.p.map(unit) : q.a ? q.a.map(at) : (q.way || q.v).map(v => at(pos(v)));
      if (G) G.start(this.el);
      if (this.wave) { const W = this.wave, was = W.t, near = i => Math.abs(turn(W.from / m.n, i / m.n)) * 1.05; W.t += dt; busy = true; for (let i = 0; i < m.count; i++) if (this.sz[i] && near(i) <= W.t && (near(i) > was || !was && !near(i))) this.sz[i].v += 13; if (W.t > .62) this.wave = null; }
      const traces = [];
      for (const q of tris) {
        let o = this.on.get(q.id) ?? 1; const want = !lit || lit(q) ? 1 : 0; if (o !== want) { o = follow(o, want, dt, 14, .01); busy = true; if (o === 1) this.on.delete(q.id); else this.on.set(q.id, o); }
        const k = (q.k ?? 1) * (.05 + .95 * o), u = q.u ?? 1; if (k < .005 || u <= .002) continue;
        const pts = corners(q), c = q.m ? blend(PART[q.c], PART[q.c2], q.m) : P[PART[q.c]], own = q.fill ?? m.fill, solid = clamp((own - .5) / .3);
        const edge = mix(mix(.6, .9, Math.max(this.dim, q.glow || 0) * o), 1, solid), fill = Math.max(own, q.glow || 0, .34 * this.dim * o);
        const paper = (q.m > .5 ? q.c2 : q.c) === 2 ? 0 : solid, sw = paper ? mix(wide, Math.min(wide, 19 / m.n), paper) : wide;
        const strokeCss = paper ? blend(PART[q.c], 'paper', paper) : c;
        /* Two-stage emergence when u < 1: crisp 2D perimeter traces A -> B -> C -> A while full triangle fill blooms smoothly inside */
        const fillGain = u < 1 ? quint(clamp((u - .26) / .74)) : 1;
        const edgeGain = u < 1 ? quint(clamp((u - .72) / .28)) : 1;
        if (u < .98) {
          const traceA = k * edge * (1 - quint(clamp((u - .76) / .22)));
          if (traceA > .004) traces.push({ pts, p: clamp(u / .84), stroke: strokeCss, sw, alpha: traceA, stylus: !!q.stylus && u < .84 });
        }
        const fa = k * fill * fillGain, ea = k * edge * edgeGain;
        if (fa <= .003 && ea <= .003) continue;
        if (G) {
          const col = q.m ? Flat.rgb(PART[q.c], PART[q.c2], q.m) : Flat.rgb(PART[q.c]);
          G.add(pts, sw, col, fa, paper ? Flat.rgb(PART[q.c], 'paper', paper) : col, ea);
          continue;
        }
        poly(g, pts);
        if (fa > .003) { g.fillStyle = c; g.globalAlpha = fa; g.fill(); }
        if (ea > .003) { g.strokeStyle = strokeCss; g.lineWidth = sw; g.globalAlpha = ea; g.stroke(); }
      }
      if (G) G.end();
      /* Draw active perimeter traces & subtle attached stylus tips on top of WebGL layer */
      if (traces.length) {
        const tips = [];
        for (const tr of traces) {
          const tip = tracePerimeter(g, tr.pts, tr.p, tr.stroke, tr.sw, tr.alpha);
          if (tip && tr.stylus && tr.p > .02 && tr.p < .97) tips.push([tip, tr.alpha]);
        }
        for (const [tip, a] of tips) {
          g.globalAlpha = a * .26; g.strokeStyle = P.ink; g.lineWidth = Math.max(1.1, w / 380);
          g.beginPath(); g.arc(tip[0], tip[1], w / 86, 0, TAU); g.stroke();
          g.globalAlpha = a * .92; dot(g, tip, w / 150, P.ink);
        }
        g.globalAlpha = 1;
      }
      if (m.ghosts) for (const q of m.ghosts) { poly(g, q.v.map(v => at(pos(v)))); g.fillStyle = g.strokeStyle = P.ink; g.lineWidth = wide; g.globalAlpha = .035 * q.k; g.fill(); g.globalAlpha = .26 * q.k; g.stroke(); }
      if (this.marks.length) {
        g.fillStyle = P.red; g.strokeStyle = P.red; g.lineWidth = Math.max(1.1, w / 380);
        g.beginPath();
        for (const k of this.marks) {
          const u = calm.matches ? 1 : clamp((t - (k[2] ??= t)) / 280), X = w / 2 + k[0] * R, Y = h / 2 + k[1] * R, z = w / 300 * (u < 1 ? out(u) * (1 + 1.25 * (1 - u)) : 1);
          if (u < 1) busy = true;
          g.moveTo(X + z, Y); g.arc(X, Y, z, 0, TAU);
        }
        g.globalAlpha = .78; g.fill();
        /* Delicate expanding micro-rings on newly discovered crossing points */
        for (const k of this.marks) {
          const u = calm.matches ? 1 : clamp((t - k[2]) / 340);
          if (u >= 1) continue;
          const X = w / 2 + k[0] * R, Y = h / 2 + k[1] * R;
          g.globalAlpha = (1 - u) * .42;
          g.beginPath(); g.arc(X, Y, w / 240 + out(u) * (w / 58), 0, TAU); g.stroke();
        }
        g.globalAlpha = 1;
      }
      /* the triangles that are being tested: crisp fading radar outlines */
      if (this.trace.length) { g.strokeStyle = P.ink; g.lineWidth = Math.max(1.2, w / 320); for (const q of this.trace) { q.k -= dt / .28; if (q.k <= 0) continue; poly(g, q.v.map(v => at(pos(v)))); g.globalAlpha = q.k * q.k * .52; g.stroke(); } g.globalAlpha = 1; this.trace = this.trace.filter(q => q.k > 0); busy = true; }
      if (m.stop) {
        const { p, s, k, pulse = 0, alpha = 1 } = m.stop, L = p.map(unit), x = L[L.length - 1], c = blend('ink', 'red', .35 + .65 * k);
        g.globalAlpha = alpha;
        if (k > .01) {
          const [a, b] = s.map(i => at(pos(i)));
          for (const [wd, col] of [[w / 105, P.paper], [w / 170, P.red]]) for (const e of [a, b]) line(g, x, [mix(x[0], e[0], k), mix(x[1], e[1], k)], wd, col);
        }
        g.strokeStyle = c; g.lineWidth = Math.max(1.5, w / 210);
        g.beginPath(); L.forEach((q, i) => i ? g.lineTo(...q) : g.moveTo(...q)); g.stroke();
        if (pulse > 0 && pulse < 1) {
          g.globalAlpha = alpha * (1 - pulse) * .62; g.strokeStyle = P.red; g.lineWidth = Math.max(1.2, w / 290);
          g.beginPath(); g.arc(x[0], x[1], w / 76 + out(pulse) * (w / 20), 0, TAU); g.stroke(); g.globalAlpha = alpha;
        }
        if (k > .02) dot(g, x, w / 62 * k, P.paper);
        dot(g, x, mix(w / 140, w / 86, k), c);
        g.globalAlpha = 1;
      }

      /* the line that is being drawn: its loose end runs from the last point to the next one, and back when there is none */
      const E = this.ends, U = a => { const p = on(0, 0, a, 1); return [p[0], p[1]]; }; chain.forEach((i, j) => { const p = U(pos(i)); if (!E[j]) E[j] = { p: j ? E[j - 1].p.slice() : p.slice() }; E[j].to = p; E[j].soft = j >= this.sel.length; });
      while (E.length > chain.length) { const e = E[E.length - 1], b = E.length > 1 ? E[E.length - 2] : null; if (!b || chain.length === 0 || Math.hypot(e.p[0] - b.p[0], e.p[1] - b.p[1]) < .02) E.pop(); else { e.to = b.p; e.soft = true; break; } }
      for (const e of E) for (const j of [0, 1]) { e.p[j] = follow(e.p[j], e.to[j], dt, 26, .003); if (e.p[j] !== e.to[j]) busy = true; }
      const key = chain.length === 3 ? [...chain].sort((a, b) => a - b).join() : ''; if (key !== this.key) { this.key = key; this.verdict = key && this.test ? this.test(key.split(',').map(Number)) : null; this.since = t; }
      const v = this.verdict, tone = v ? v.has ? 'ink' : v.hit ? 'red' : 'leaf' : 'ink', px = p => [w / 2 + p[0] * R, h / 2 + p[1] * R]; let hit = null, much = 0;
      if (E.length > 1) { const L = E.map(e => px(e.p)); g.strokeStyle = g.fillStyle = P[tone]; g.lineWidth = w / 200; if (L.length === 3) { poly(g, L); g.globalAlpha = .16; g.fill(); } g.globalAlpha = 1; if (L.length === 3) g.stroke(); else line(g, L[0], L[1], w / 200, P.ink); }
      if (v && v.hit) { hit = v.hit; much = calm.matches ? 1 : clamp((t - this.since) / 340); if (much < 1) busy = true; } else if (m.clash) { [hit, much] = m.clash; }
      if (hit && much > 0) {
        const L = [hit.p, hit.q].map(s => s.map(i => at(pos(i)))), [[a, b], [c, e]] = L, D = (b[0] - a[0]) * (e[1] - c[1]) - (b[1] - a[1]) * (e[0] - c[0]), k = ((c[0] - a[0]) * (e[1] - c[1]) - (c[1] - a[1]) * (e[0] - c[0])) / D, x = [mix(a[0], b[0], k), mix(a[1], b[1], k)], u = quint(clamp(much / .72)), z = out(clamp((much - .52) / .48)), ring = clamp((much - .52) / .48);
        /* the two opposite sides illuminate smoothly from their corners until they strike at the crossing, pulsing a crisp ring */
        g.globalAlpha = 1; for (const [wd, col] of [[w / 72, P.paper], [w / 118, P.red]]) for (const s of [a, b, c, e]) line(g, s, [mix(s[0], x[0], u), mix(s[1], x[1], u)], wd, col);
        if (ring > 0 && ring < 1) { g.globalAlpha = (1 - ring) * .68; g.strokeStyle = P.red; g.lineWidth = Math.max(1.4, w / 270); g.beginPath(); g.arc(x[0], x[1], w / 56 + out(ring) * (w / 16), 0, TAU); g.stroke(); g.globalAlpha = 1; }
        if (z > 0) { dot(g, x, w / 46 * z, P.paper); dot(g, x, w / 68 * z, P.red); }
      }

      /* points, precision focus rings, and numbers at a constant distance */
      g.globalAlpha = 1; this.rims = [];
      for (let i = 0; i < m.count; i++) {
        const s = this.sz[i] || (this.sz[i] = { x: 1, v: 0 }), y = this.gold[i] || (this.gold[i] = { x: 0, v: 0 }), share = hit && hit.r === i && much > .1, big = this.sel.includes(i) || this.hover === i && (this.labels || focus === i || chain.includes(i));
        if (spring(s, share ? 1.9 : big ? this.held && this.hover === i ? 1.2 : 1.48 : 1, dt)) busy = true; if (spring(y, share ? 1 : 0, dt)) busy = true;
        const da = m.dotAlpha ? m.dotAlpha(i) : 1, ds = m.dotScale ? m.dotScale(i) : 1;
        if (da <= .01 || ds <= .02) continue;
        const q = at(pos(i)), rr = r * s.x * ds, au = clamp(y.x);
        g.globalAlpha = da;
        if (au > .01) {
          dot(g, q, rr + r * .52 * au, P.paper);
          g.globalAlpha = da * .55 * au; g.strokeStyle = P.sun; g.lineWidth = Math.max(1.4, w / 300);
          g.beginPath(); g.arc(q[0], q[1], rr + r * (1.08 + .35 * au), 0, TAU); g.stroke(); g.globalAlpha = da;
        } else if (big && !share) {
          g.globalAlpha = da * .48; g.strokeStyle = P.ink; g.lineWidth = Math.max(1.2, w / 340);
          g.beginPath(); g.arc(q[0], q[1], rr + r * .82, 0, TAU); g.stroke(); g.globalAlpha = da;
        }
        dot(g, q, rr, au > .01 ? blend('ink', 'sun', au) : P.ink);
        if (this.labels) { /* the ring counts as part of the point */ const out_ = rr + r * Math.max(1.43 * au, big ? .82 * clamp((s.x - 1) / .2) : 0), d = R + out_ + GAP + size * .5, p = on(w, h, pos(i), d); g.fillStyle = P.ink; g.globalAlpha = da * (m.count - i > 1 ? 1 : clamp((m.n - i) * 2)); Flat.label(g, i + 1, p[0], p[1], size, 600); this.rims[i] = d - size * .5 - R - out_; }
      }
      g.globalAlpha = 1;
      this.sz.length = this.gold.length = m.count; return busy;
    }
  }

  /* real buttons over the points, for the keyboard and for screen readers. On a Stage the pointer goes through them, to near(). */
  class Pins {
    constructor(stage, layer, pick, most = 56) { this.s = stage; this.l = layer; this.b = []; this.f = pick; this.most = most; stage.onsize = () => this.place(); }
    set(n) {
      if (n === this.b.length) return; this.l.textContent = ''; const peek = i => this.s.peek && this.s.peek(i);
      this.b = Array.from({ length: n }, (_, i) => { const b = document.createElement('button'); b.type = 'button'; b.className = 'pin'; b.tabIndex = i ? -1 : 0; b.setAttribute('aria-label', 'Point ' + (i + 1)); b.setAttribute('aria-pressed', 'false'); b.onclick = () => this.f(i); b.onfocus = () => b.matches(':focus-visible') && peek(i); b.onblur = () => this.s.hover === i && !b.matches(':hover') && peek(-1); b.onkeydown = e => { const d = { ArrowRight: 1, ArrowDown: 1, ArrowLeft: -1, ArrowUp: -1 }[e.key]; if (d) { e.preventDefault(); this.b.forEach(x => x.tabIndex = -1); const c = this.b[(i + d + n) % n]; c.tabIndex = 0; c.focus(); } }; return b; }); this.l.append(...this.b); this.place(); if ('choose' in this.s) { this.l.classList.add('keys'); this.s.choose = n ? this.f : null; }
    }
    place() { const n = this.b.length; if (!n || !this.s.xy(0)) return; const d = Math.max(26, Math.min(this.most, this.s.el.clientWidth * 2.4 / n)); this.b.forEach((b, i) => { const p = this.s.xy(i / n); b.style.width = b.style.height = d + 'px'; b.style.transform = `translate(${p[0] - d / 2}px,${p[1] - d / 2}px)`; }); }
    mark(sel) { this.b.forEach((b, i) => b.setAttribute('aria-pressed', sel.includes(i))); }
  }
  root.Stage = Object.assign(Stage, { turn, win, fan, thread, swing, spot, quint }); root.Pins = Pins;
})(window);
