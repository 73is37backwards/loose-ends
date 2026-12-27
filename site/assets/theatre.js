/* A small theatre made of paper: boxes, windows, discs and half discs in flat colours under one sun. Every frame says what is on the stage; two painters can show it,
   one on the graphics card, with shadows, and a plain one for machines without a card. Every colour has two values, one for the day and one for the night, and the
   night comes as a circle that grows on the screen */
(function (root) {
  'use strict';
  const SIZE = 16, TOP = 1, TURN = 2, MOST = { box: 420, pane: 760, disc: 160, half: 80 }, CAST = ['box', 'disc', 'half'];
  const add = (a, b) => [a[0] + b[0], a[1] + b[1], a[2] + b[2]], sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]], dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2], cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]], unit = a => { const l = Math.hypot(...a) || 1; return [a[0] / l, a[1] / l, a[2] / l]; };
  const mul = (a, b) => { const o = new Float32Array(16); for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) { let s = 0; for (let k = 0; k < 4; k++) s += a[k * 4 + j] * b[i * 4 + k]; o[i * 4 + j] = s; } return o; };
  const turn = (q, v) => { const [x, y, z, w] = q, tx = 2 * (y * v[2] - z * v[1]), ty = 2 * (z * v[0] - x * v[2]), tz = 2 * (x * v[1] - y * v[0]); return [v[0] + w * tx + y * tz - z * ty, v[1] + w * ty + z * tx - x * tz, v[2] + w * tz + x * ty - y * tx]; };

  /* The camera looks at a point from a side and a height, with a long lens. The middle of the picture may lie anywhere on the screen */
  class Lens {
    constructor() { this.f = 1 / Math.tan(11 * Math.PI / 180); }
    /* c: { x, y, z: the point it looks at; side, high: angles; far: distance; u, v: where that point is on the screen, 0..1 } */
    set(c, w, h) {
      const cy = Math.cos(c.high), sy = Math.sin(c.high), cs = Math.cos(c.side), ss = Math.sin(c.side), back = [ss * cy, sy, cs * cy], right = [cs, 0, -ss], up = cross(back, right), eye = [c.x + back[0] * c.far, c.y + back[1] * c.far, c.z + back[2] * c.far], near = Math.max(1, c.far - 40), last = c.far + 90, f = this.f;
      Object.assign(this, { eye, right, up, back, w, h, u: c.u, v: c.v, s: f * h / 2 }); const view = new Float32Array([right[0], up[0], back[0], 0, right[1], up[1], back[1], 0, right[2], up[2], back[2], 0, -dot(right, eye), -dot(up, eye), -dot(back, eye), 1]);
      const proj = new Float32Array([f * h / w, 0, 0, 0, 0, f, 0, 0, 1 - 2 * c.u, 2 * c.v - 1, (last + near) / (near - last), -1, 0, 0, 2 * last * near / (near - last), 0]); this.m = mul(proj, view); return this;
    }
    /* a point of the stage on the screen, with its distance; and the point at a height that is under a point of the screen. Everybody looks down on this stage, so there is one */
    see(p) { const d = sub(p, this.eye), z = -dot(d, this.back); return [this.u * this.w + dot(d, this.right) * this.s / z, this.v * this.h - dot(d, this.up) * this.s / z, z]; }
    ray(x, y) { const a = (x - this.u * this.w) / this.s, b = (this.v * this.h - y) / this.s; return unit([this.right[0] * a + this.up[0] * b - this.back[0], this.right[1] * a + this.up[1] * b - this.back[1], this.right[2] * a + this.up[2] * b - this.back[2]]); }
    floor(x, y, high) { const d = this.ray(x, y), k = (high - this.eye[1]) / d[1]; return [this.eye[0] + d[0] * k, high, this.eye[2] + d[2] * k]; }
  }

  /* what is on the stage, as numbers: sixteen for each thing */
  class Troupe {
    constructor() { this.layer = 0; for (const k in MOST) this[k] = { a: new Float32Array(MOST[k] * SIZE), n: 0 }; }
    clear() { for (const k in MOST) this[k].n = 0; this.layer = 0; }
    put(L, most, x, y, z, edge, hx, hy, hz, c, qx, qy, qz, qw, d, k, mode) { if (L.n >= most) return; const o = L.n++ * SIZE, a = L.a; a[o] = x; a[o + 1] = y; a[o + 2] = z; a[o + 3] = edge; a[o + 4] = hx; a[o + 5] = hy; a[o + 6] = hz; a[o + 7] = c; a[o + 8] = qx; a[o + 9] = qy; a[o + 10] = qz; a[o + 11] = qw; a[o + 12] = d; a[o + 13] = k; a[o + 14] = mode; a[o + 15] = this.layer; }
    /* a box in the colour c. With mode TOP its upper face has the colour d inside a circle that covers all of it when k is 1 */
    addBox(x, y, z, hx, hy, hz, edge, c, d = c, k = 0, mode = 0, q = ONE) { this.put(this.box, MOST.box, x, y, z, edge, hx, hy, hz, c, q[0], q[1], q[2], q[3], d, k, mode); }
    /* a leaf with one colour in front and another behind */
    addPane(x, y, z, hx, hy, hz, front, behind, q) { this.put(this.pane, MOST.pane, x, y, z, 0, hx, hy, hz, front, q[0], q[1], q[2], q[3], behind, 0, TURN); }
    addDisc(x, y, z, r, hy, edge, c, d = c, k = 0) { this.put(this.disc, MOST.disc, x, y, z, edge, r, hy, r, c, 0, 0, 0, 1, d, k, 0); }
    /* half a disc. Its flat side looks at the angle t on the floor */
    addHalf(x, y, z, r, hy, edge, t, c, d = c, k = 0) { this.put(this.half, MOST.half, x, y, z, edge, r, hy, r, c, 0, Math.sin(t / 2), 0, Math.cos(t / 2), d, k, 0); }
  }
  const ONE = [0, 0, 0, 1];
  /* a turn around the long side of the stage, and the one that lays a rod along the line from a to b */
  const tip = a => [Math.sin(a / 2), 0, 0, Math.cos(a / 2)], along = (a, b) => { const d = unit(sub(b, a)), c = [0, -d[2], d[1]], w = 1 + d[0], l = Math.hypot(c[1], c[2], w); return l < 1e-6 ? [0, 0, 1, 0] : [0, c[1] / l, c[2] / l, w / l]; };

  /* ---- the shapes ---- */
  const shapes = () => {
    const S = [-1, 1], tri = L => new Float32Array(L.flat()), plain = [], edged = [], round = []; const quad = (O, a, b, c, d, n) => { for (const p of [a, b, c, a, c, d]) O.push([...p, ...n]); };
    /* a corner of a box, moved out along one axis by the width of the edge */
    const at = (s, k) => [...s, ...[0, 1, 2].map(i => i === k ? s[i] : 0)]; for (const k of [0, 1, 2]) for (const e of S) { const i = (k + 1) % 3, j = (k + 2) % 3, c = (u, v) => { const s = []; s[k] = e; s[i] = u; s[j] = v; return at(s, k); }, n = [0, 0, 0]; n[k] = e; const L = e > 0 ? [c(-1, -1), c(1, -1), c(1, 1), c(-1, 1)] : [c(-1, -1), c(-1, 1), c(1, 1), c(1, -1)]; quad(plain, ...L, n); quad(edged, ...L, n); }
    for (const k of [0, 1, 2]) for (const u of S) for (const v of S) { const i = (k + 1) % 3, j = (k + 2) % 3, c = (w, m) => { const s = []; s[k] = w; s[i] = u; s[j] = v; return at(s, m); }, n = [0, 0, 0]; n[i] = u * Math.SQRT1_2; n[j] = v * Math.SQRT1_2; const L = [c(-1, i), c(1, i), c(1, j), c(-1, j)]; quad(edged, ...(u * v > 0 ? L.reverse() : L), n); }
    for (const x of S) for (const y of S) for (const z of S) { const s = [x, y, z], n = s.map(t => t / Math.sqrt(3)), L = [at(s, 0), at(s, 1), at(s, 2)]; if (x * y * z < 0) L.reverse(); for (const p of L) edged.push([...p, ...n]); }
    const N = 44, dir = i => [Math.cos(i / N * Math.PI * 2), Math.sin(i / N * Math.PI * 2)]; for (let i = 0; i < N; i++) { const [a, b] = dir(i), [c, d] = dir(i + 1), r = Math.SQRT1_2, up = [0, 1, 0]; for (const p of [[0, 1, 0], [c, 1, d], [a, 1, b]]) round.push([...p, ...up, ...up]);
      const ring = (p0, p1, p2, p3, n0, n1) => { for (const [p, n] of [[p0, n0], [p1, n1], [p2, n1], [p0, n0], [p2, n1], [p3, n0]]) round.push([...p, ...n]); }; ring([a, 1, b, 0, 1, 0], [c, 1, d, 0, 1, 0], [c, 1, d, c, 0, d], [a, 1, b, a, 0, b], [a * r, r, b * r], [c * r, r, d * r]); ring([a, 1, b, a, 0, b], [c, 1, d, c, 0, d], [c, -1, d, c, 0, d], [a, -1, b, a, 0, b], [a, 0, b], [c, 0, d]); }
    /* half a disc: its round side, and a flat one that looks along x. Each triangle is turned to look outwards */
    const cut = [], side = v => [0, 1, 2].map(i => v[i] * .8 + v[3 + i] * .2), look = (A, B, C) => { const [a, b, c] = [A, B, C].map(side), n = [0, 1, 2].map(i => A[6 + i] + B[6 + i] + C[6 + i]); cut.push(...(dot(cross(sub(b, a), sub(c, a)), n) < 0 ? [A, C, B] : [A, B, C])); }, four = (A, B, C, D) => { look(A, B, C); look(A, C, D); }, h = Math.SQRT1_2, lid = (x, z) => [x, 1, z, 0, 1, 0, 0, 1, 0];
    for (let i = 0; i < N / 2; i++) { const [a, b] = dir(i + N / 4), [c, d] = dir(i + 1 + N / 4), rim = (x, z) => [[x, 1, z, 0, 1, 0, x * h, h, z * h], [x, 1, z, x, 0, z, x * h, h, z * h]], wall = (x, y, z) => [x, y, z, x, 0, z, x, 0, z], [p, q] = rim(a, b), [r, s] = rim(c, d); look(lid(0, 0), lid(a, b), lid(c, d)); four(p, q, s, r); four(wall(a, 1, b), wall(a, -1, b), wall(c, -1, d), wall(c, 1, d)); }
    { const P = (y, z, e, n) => [0, y, z, ...e, ...n], X = [1, 0, 0], U = [0, 1, 0]; four(P(1, -1, X, X), P(1, 1, X, X), P(-1, 1, X, X), P(-1, -1, X, X)); four(P(1, -1, U, [h, h, 0]), P(1, 1, U, [h, h, 0]), P(1, 1, X, [h, h, 0]), P(1, -1, X, [h, h, 0])); for (const z of S) { const O = [0, 0, z], n = [h, 0, z * h]; four(P(1, z, X, n), P(1, z, O, n), P(-1, z, O, n), P(-1, z, X, n)); look(P(1, z, U, U), P(1, z, X, U), P(1, z, O, U)); } }
    return { plain: tri(plain), edged: tri(edged), round: tri(round), cut: tri(cut) };
  };

  const HEAD = `#version 300 es
  precision highp float;precision highp int;`, THINGS = `${HEAD}
  layout(location=0)in vec3 aP;layout(location=1)in vec3 aE;layout(location=2)in vec3 aN;layout(location=3)in vec4 i0;layout(location=4)in vec4 i1;layout(location=5)in vec4 i2;layout(location=6)in vec4 i3;
  uniform mat4 uV,uL;uniform vec3 uSun;uniform float uOut;out vec3 vN;out vec3 vS;out vec3 vQ;flat out vec4 vK;
  vec3 turn(vec4 q,vec3 v){return v+2.*cross(q.xyz,cross(q.xyz,v)+q.w*v);}
  void main(){vec3 l=aP*(i1.xyz-i0.w)+aE*i0.w,p=i0.xyz+turn(i2,l),n=turn(i2,aN);vN=n;vQ=vec3(aP.xz*(i1.xz-i0.w)/i1.xz,i3.z>1.5?aN.z:aN.y);vK=vec4(i1.w,i3.x,i3.y,i3.z);
    vec4 s=uL*vec4(p+n*uOut*(1.6-max(dot(n,uSun),0.)),1.);vS=s.xyz*.5+.5;gl_Position=uV*vec4(p,1.);}`;
  /* a face in full sun has its colour exactly as it is written; in the shade it is a darker and slightly colder one */
  const PAINT = n => `${HEAD}precision highp sampler2DShadow;
  in vec3 vN;in vec3 vS;in vec3 vQ;flat in vec4 vK;uniform sampler2DShadow uS;uniform vec3 uSun,uDay[${n}],uNight[${n}],uCool,uDeep;uniform float uOwn[${n}],uSoft;uniform vec4 uMoon;out vec4 o;
  float tap(float x,float y){return textureLod(uS,vec3(vS.xy+vec2(x,y)*uSoft,vS.z),0.);}
  /* where the four corners agree there is no edge of a shadow, and nothing else has to be asked. That is nearly everywhere */
  float sun(){if(any(greaterThan(abs(vS-.5),vec3(.499))))return 1.;float s=tap(-1.5,-1.5)+tap(1.5,-1.5)+tap(-1.5,1.5)+tap(1.5,1.5);if(s<=0.||s>=4.)return s*.25;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)if((i!=0&&i!=3)||(j!=0&&j!=3))s+=tap(float(i)-1.5,float(j)-1.5);return s/16.;}
  void main(){vec3 n=normalize(vN);int a=int(vK.x+.5),b=int(vK.y+.5);float k=vK.z;
    if(vK.w>1.5)k=vQ.z>.01?0.:1.;
    else if(vK.w>.5){if(vQ.z<.5)k=0.;else{float r=length(vQ.xy),w=fwidth(r);k=k<=0.?0.:1.-smoothstep(k*1.46-w,k*1.46+w,r);}}
    float d=dot(n,uSun)/uSun.y,l=.3*(.5+.5*n.y)+.7*(d>0.?min(d,1.)*sun():0.),m=length(gl_FragCoord.xy-uMoon.xy),t=1.-smoothstep(uMoon.z-1.,uMoon.z+1.,m);if(uMoon.w<.5)t=1.-t;
    float own=mix(uOwn[a],uOwn[b],k);vec3 day=mix(uDay[a],uDay[b],k)*mix(uCool,vec3(1),max(l,own*.94)),dark=mix(uNight[a],uNight[b],k)*mix(uDeep,vec3(1),max(l,own));o=vec4(mix(day,dark,t),1.);}`;

  /* ---- the painter on the graphics card ---- */
  class Card {
    constructor(canvas, colours) {
      const g = canvas.getContext('webgl2', { antialias: true, alpha: false, powerPreference: 'high-performance' }); if (!g || Flat.slow(g)) throw Error('no card'); this.g = g; this.el = canvas; this.n = colours; this.lost = false; canvas.addEventListener('webglcontextlost', e => { e.preventDefault(); this.lost = true; }); canvas.addEventListener('webglcontextrestored', () => { this.lost = false; this.make(); if (this.back) this.back(); }); this.make();
    }
    make() {
      const g = this.g, build = (v, f) => { const p = g.createProgram(); for (const [t, s] of [[g.VERTEX_SHADER, v], [g.FRAGMENT_SHADER, f]]) { const h = g.createShader(t); g.shaderSource(h, s); g.compileShader(h); g.attachShader(p, h); } g.linkProgram(p); if (!g.getProgramParameter(p, g.LINK_STATUS)) throw Error(g.getProgramInfoLog(p)); const u = {}; for (let i = g.getProgramParameter(p, g.ACTIVE_UNIFORMS); i--;) { const n = g.getActiveUniform(p, i).name.replace('[0]', ''); u[n] = g.getUniformLocation(p, n); } return { p, u }; };
      this.things = build(THINGS, PAINT(this.n)); this.shade = build(THINGS, `${HEAD}\nvoid main(){}`); this.sky = build(`${HEAD}\nvoid main(){gl_Position=vec4(gl_VertexID==1?3.:-1.,gl_VertexID==2?3.:-1.,1.,1.);}`, `${HEAD}\nuniform vec4 uMoon;uniform vec3 uDay,uNight;out vec4 o;void main(){float t=1.-smoothstep(uMoon.z-1.,uMoon.z+1.,length(gl_FragCoord.xy-uMoon.xy));o=vec4(mix(uDay,uNight,uMoon.w<.5?1.-t:t),1.);}`); this.none = g.createVertexArray(); const S = shapes(); this.kinds = {};
      for (const [k, shape] of [['box', 'edged'], ['pane', 'plain'], ['disc', 'round'], ['half', 'cut']]) { const vao = g.createVertexArray(), b = g.createBuffer(), i = g.createBuffer(); g.bindVertexArray(vao); g.bindBuffer(g.ARRAY_BUFFER, b); g.bufferData(g.ARRAY_BUFFER, S[shape], g.STATIC_DRAW); for (let l = 0; l < 3; l++) { g.enableVertexAttribArray(l); g.vertexAttribPointer(l, 3, g.FLOAT, false, 36, l * 12); } g.bindBuffer(g.ARRAY_BUFFER, i); g.bufferData(g.ARRAY_BUFFER, MOST[k] * SIZE * 4, g.DYNAMIC_DRAW); for (let l = 0; l < 4; l++) { g.enableVertexAttribArray(3 + l); g.vertexAttribPointer(3 + l, 4, g.FLOAT, false, SIZE * 4, l * 16); g.vertexAttribDivisor(3 + l, 1); } this.kinds[k] = { vao, i, count: S[shape].length / 9 }; } g.bindVertexArray(null);
      this.cast = null; const M = this.size = Math.min(2048, g.getParameter(g.MAX_TEXTURE_SIZE)), t = this.map = g.createTexture(); g.bindTexture(g.TEXTURE_2D, t); g.texStorage2D(g.TEXTURE_2D, 1, g.DEPTH_COMPONENT24, M, M); for (const [k, v] of [[g.TEXTURE_MIN_FILTER, g.LINEAR], [g.TEXTURE_MAG_FILTER, g.LINEAR], [g.TEXTURE_WRAP_S, g.CLAMP_TO_EDGE], [g.TEXTURE_WRAP_T, g.CLAMP_TO_EDGE], [g.TEXTURE_COMPARE_MODE, g.COMPARE_REF_TO_TEXTURE], [g.TEXTURE_COMPARE_FUNC, g.LEQUAL]]) g.texParameteri(g.TEXTURE_2D, k, v);
      this.frame = g.createFramebuffer(); g.bindFramebuffer(g.FRAMEBUFFER, this.frame); g.framebufferTexture2D(g.FRAMEBUFFER, g.DEPTH_ATTACHMENT, g.TEXTURE_2D, t, 0); g.drawBuffers([g.NONE]); g.readBuffer(g.NONE); g.bindFramebuffer(g.FRAMEBUFFER, null);
    }
    /* whether everything that throws a shadow is where it was. Colours do not count */
    same(T, r) {
      const C = this.cast ||= { r: 0, box: { n: -1, a: new Float32Array(MOST.box * SIZE) }, disc: { n: -1, a: new Float32Array(MOST.disc * SIZE) }, half: { n: -1, a: new Float32Array(MOST.half * SIZE) } }; let same = C.r === r; C.r = r;
      for (const k of CAST) { const a = T[k].a, b = C[k].a, n = T[k].n * SIZE; if (C[k].n !== n) { C[k].n = n; same = false; } for (let i = 0; i < n; i++) if (b[i] !== a[i] && (i & 15) < 12 && (i & 15) !== 7) { same = false; b[i] = a[i]; } } return same;
    }
    show(T, lens, o) {
      const g = this.g; if (this.lost) return; for (const k in this.kinds) if (T[k].n) { g.bindBuffer(g.ARRAY_BUFFER, this.kinds[k].i); g.bufferSubData(g.ARRAY_BUFFER, 0, T[k].a, 0, T[k].n * SIZE); }
      /* the sun sees the whole stage from far away */
      const s = unit(o.sun), r = o.reach, x = unit(cross([0, 1, 0], s)), y = cross(s, x), m = o.middle, L = new Float32Array([x[0] / r, y[0] / r, -s[0] / (2 * r), 0, x[1] / r, y[1] / r, -s[1] / (2 * r), 0, x[2] / r, y[2] / r, -s[2] / (2 * r), 0, -dot(x, m) / r, -dot(y, m) / r, dot(s, m) / (2 * r), 1]);
      const go = (p, k) => { const K = this.kinds[k]; if (T[k].n) { g.useProgram(p.p); g.bindVertexArray(K.vao); g.drawArraysInstanced(g.TRIANGLES, 0, K.count, T[k].n); } }, all = (p, f) => { g.useProgram(p.p); f(p.u); };
      g.enable(g.DEPTH_TEST); g.enable(g.CULL_FACE); if (!this.same(T, r)) { g.bindFramebuffer(g.FRAMEBUFFER, this.frame); g.viewport(0, 0, this.size, this.size); g.clear(g.DEPTH_BUFFER_BIT); g.enable(g.POLYGON_OFFSET_FILL); g.polygonOffset(1.5, 3); all(this.shade, u => { g.uniformMatrix4fv(u.uV, false, L); if (u.uL) g.uniformMatrix4fv(u.uL, false, L); }); for (const k of CAST) go(this.shade, k); g.disable(g.POLYGON_OFFSET_FILL); }
      g.bindFramebuffer(g.FRAMEBUFFER, null); g.viewport(0, 0, this.el.width, this.el.height); g.clear(g.DEPTH_BUFFER_BIT); const moon = [o.moon[0] * o.dpr, this.el.height - o.moon[1] * o.dpr, o.moon[2] * o.dpr, o.moon[3]]; g.activeTexture(g.TEXTURE0); g.bindTexture(g.TEXTURE_2D, this.map);
      all(this.things, u => { g.uniformMatrix4fv(u.uV, false, lens.m); g.uniformMatrix4fv(u.uL, false, L); g.uniform3fv(u.uSun, s); g.uniform3fv(u.uDay, o.day); g.uniform3fv(u.uNight, o.night); g.uniform1fv(u.uOwn, o.own); g.uniform3fv(u.uCool, o.cool); g.uniform3fv(u.uDeep, o.deep); g.uniform1f(u.uOut, r / this.size * 2.4); g.uniform1f(u.uSoft, 1.35 / this.size); g.uniform4fv(u.uMoon, moon); g.uniform1i(u.uS, 0); });
      /* what is in front comes first, the floor last, and the sky only where nothing is: no point is painted twice */ for (const k of ['half', 'disc', 'pane', 'box']) go(this.things, k);
      g.depthFunc(g.LEQUAL); all(this.sky, u => { g.uniform4fv(u.uMoon, moon); g.uniform3fv(u.uDay, o.day.slice(0, 3)); g.uniform3fv(u.uNight, o.night.slice(0, 3)); }); g.bindVertexArray(this.none); g.drawArrays(g.TRIANGLES, 0, 3); g.depthFunc(g.LESS); g.bindVertexArray(null);
    }
  }

  /* ---- the plain painter: the same stage from the back to the front, without shadows ---- */
  class Plain {
    constructor(canvas) { this.g = canvas.getContext('2d'); this.el = canvas; }
    show(T, lens, o) {
      const { g, el } = this, sun = unit(o.sun), css = c => `rgb(${c.map(v => Math.round(v * 255)).join()})`, R = Math.hypot(el.width, el.height) / o.dpr, full = o.moon[2] >= R * 1.5, some = o.moon[2] > 0 && !full, inside = o.moon[3] > .5; g.setTransform(o.dpr, 0, 0, o.dpr, 0, 0);
      const colour = (night, c, d, k, l) => { const L = night ? o.night : o.day, own = Math.max(l, o.own[c] * (night ? 1 : .94)), m = night ? o.deep : o.cool; return css([0, 1, 2].map(i => (L[c * 3 + i] + (L[d * 3 + i] - L[c * 3 + i]) * k) * (m[i] + (1 - m[i]) * own))); }, lit = n => { const d = dot(n, sun) / sun[1]; return .3 * (.5 + .5 * n[1]) + .7 * Math.max(0, Math.min(1, d)); };
      const poly = L => { g.beginPath(); for (const p of L) g.lineTo(p[0], p[1]); g.closePath(); g.fill(); };
      const FACE = [[0, 1], [0, -1], [1, 1], [1, -1], [2, 1], [2, -1]], paint = night => {
        const base = night ? o.night : o.day; g.fillStyle = css([base[0], base[1], base[2]]); g.fillRect(0, 0, el.width / o.dpr, el.height / o.dpr);
        const L = []; for (const k of ['box', 'pane', 'disc', 'half']) for (let i = 0; i < T[k].n; i++) { const a = T[k].a, j = i * SIZE; if (k === 'box' && a[j + 4] > 40) continue; const p = [a[j], a[j + 1], a[j + 2]]; L.push([k, j, a[j + SIZE - 1] * 1e3 + dot(sub(p, lens.eye), lens.back) + (k === 'disc' || k === 'half' ? .5 : 0)]); } L.sort((a, b) => a[2] - b[2]);
        for (const [k, j] of L) {
          const a = T[k].a, p = [a[j], a[j + 1], a[j + 2]], h = [a[j + 4], a[j + 5], a[j + 6]], c = a[j + 7], q = [a[j + 8], a[j + 9], a[j + 10], a[j + 11]], d = a[j + 12], m = a[j + 13], mode = a[j + 14];
          if (k === 'disc') { const s = lens.see(p), r = h[0] * lens.s / s[2], e = Math.abs(lens.back[1]), b = lens.see([p[0], p[1] - h[1], p[2]]), t = lens.see([p[0], p[1] + h[1], p[2]]); g.fillStyle = colour(night, c, d, m, .62); g.beginPath(); g.ellipse(b[0], b[1], r, r * e, 0, 0, Math.PI); g.ellipse(t[0], t[1], r, r * e, 0, Math.PI, 0); g.fill(); g.fillStyle = colour(night, c, d, m, 1); g.beginPath(); g.ellipse(t[0], t[1], r, r * e, 0, 0, Math.PI * 2); g.fill(); continue; }
          if (k === 'half') { const at = (u, y) => { const w = u > 12 ? -1 : u; return lens.see(add(p, turn(q, [w < 0 ? 0 : -Math.sin(w / 12 * Math.PI) * h[0], y * h[1], w < 0 ? h[0] : Math.cos(w / 12 * Math.PI) * h[0]]))); }; for (let u = 0; u < 13; u++) { const n = turn(q, u > 11 ? [1, 0, 0] : [-Math.sin((u + .5) / 12 * Math.PI), 0, Math.cos((u + .5) / 12 * Math.PI)]); if (dot(n, sub(lens.eye, p)) <= 0) continue; g.fillStyle = colour(night, c, d, m, lit(n)); poly([at(u, -1), at(u + 1, -1), at(u + 1, 1), at(u, 1)]); } g.fillStyle = colour(night, c, d, m, 1); poly(Array.from({ length: 13 }, (_, u) => at(u, 1))); continue; }
          for (const [x, s] of FACE) { const v = [0, 0, 0]; v[x] = s; const n = turn(q, v), f = add(p, turn(q, [v[0] * h[0], v[1] * h[1], v[2] * h[2]])); if (dot(n, sub(lens.eye, f)) <= 0) continue; const i = (x + 1) % 3, u = (x + 2) % 3, C = [[-1, -1], [1, -1], [1, 1], [-1, 1]].map(([A, B]) => { const w = [0, 0, 0]; w[x] = s * h[x]; w[i] = A * h[i]; w[u] = B * h[u]; return lens.see(add(p, turn(q, w))); }); const l = lit(n), other = mode === TURN && x === 2 && s < 0; g.fillStyle = colour(night, other ? d : c, d, mode ? 0 : m, l); poly(C); if (mode === TOP && x === 1 && s > 0 && m > 0) { g.fillStyle = colour(night, d, d, 0, l); if (m >= 1) poly(C); else { const t = lens.see(f), r = m * 1.46 * h[0] * lens.s / t[2]; g.save(); g.beginPath(); for (const w of C) g.lineTo(w[0], w[1]); g.closePath(); g.clip(); g.beginPath(); g.ellipse(t[0], t[1], r, r * Math.abs(lens.back[1]), 0, 0, Math.PI * 2); g.fill(); g.restore(); } } }
        }
      };
      if (!some) return paint(full === inside); paint(!inside); g.save(); g.beginPath(); g.arc(o.moon[0], o.moon[1], o.moon[2], 0, Math.PI * 2); g.clip(); paint(inside); g.restore();
    }
  }
  const open = (canvas, colours) => { try { return new Card(canvas, colours); } catch { /* a canvas that has been asked for a card cannot be used in another way */ const c = canvas.cloneNode(false); canvas.replaceWith(c); return new Plain(c); } };
  root.Theatre = { Lens, Troupe, open, TOP, tip, along, sub, dot };
})(window);
