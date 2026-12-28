/* The land under the map of shapes. Its height at a triangle is the least number of times t that the circle has to be wound to beat it: 2t stripes.
   The graphics card paints all of it in every frame, as sharp while the view moves as when it rests. Without one the processor does it: a rough one
   at once, and the sharp one a few rows per frame. paint() takes the view: { w, h, d: size and density of the canvas, x, y: its middle, s: pixels per side
   of the triangle, inset: how far inside its border the land ends }. The arcs are whole numbers modulo 2^32, so that t times an arc is exact at any depth. */
(function (root) {
  'use strict';
  const RISE = Math.sqrt(3) / 2, STEP = .78, STOPS = 7, cap = v => Math.min(900, Math.round(90 * Math.sqrt(v.s / v.w) + 60));
  const HEAD = `#version 300 es
precision highp float;precision highp int;precision highp usampler2D;
`;
  const CORNERS = HEAD + `void main(){gl_Position=vec4(gl_VertexID==1?3.:-1.,gl_VertexID==2?3.:-1.,0,1);}`;
  /* first the height of every point: the first t that leaves the three arcs in the same half */
  const HEIGHT = HEAD + `uniform uvec2 at,right,up;uniform int cap;out uint T;
void main(){uvec2 p=uvec2(gl_FragCoord.xy),q=at+right*p.x+up*p.y,s=uvec2(0);for(int t=1;t<cap;t++){s+=q;if(((s.x^s.y)|(s.x^(0u-s.x-s.y)))<0x80000000u){T=uint(t);return;}}T=uint(cap);}`;
  /* then its colour, with the light from the upper left: a step throws a shadow, and has a bright side */
  const LIGHT = HEAD + `uniform usampler2D land;uniform int fine,r,rim;uniform vec3 stop[${STOPS}],side[3];out vec4 o;
float at(ivec2 p,float t){ivec2 z=textureSize(land,0);return p.x<0||p.y<0||p.x>=z.x||p.y>=z.y?t:float(texelFetch(land,p,0).r);}
void main(){ivec2 p=ivec2(gl_FragCoord.xy)*fine+rim;vec3 sum=vec3(0);int e=r*fine;
for(int j=0;j<fine;j++)for(int i=0;i<fine;i++){ivec2 q=p+ivec2(i,j);float t=at(q,1.),a=at(q+ivec2(-e,e),t),b=at(q+3*ivec2(-e,e),t),c=at(q+ivec2(e,-e),t),u=min(${(STOPS - 1.001).toFixed(3)},log2(t)*${STEP}),k=1.;int n=int(u);
if(a>t)k*=.7;else if(b>t)k*=.86;if(a<t)k*=1.16;if(c<t)k*=.9;sum+=clamp(mix(stop[n],stop[n+1],u-float(n))*k+(k>1.?14./255.:0.),0.,1.);}
vec3 f=vec3(gl_FragCoord.xy,1);float d=min(dot(side[0],f),min(dot(side[1],f),dot(side[2],f)));o=vec4(sum/float(fine*fine),1)*clamp(d+.5,0.,1.);}`;

  class Card {
    constructor(el, lost) {
      const c = this.c = document.createElement('canvas'), g = this.g = c.getContext('webgl2', { antialias: false, depth: false, stencil: false, failIfMajorPerformanceCaveat: true }); if (!g || Flat.slow(g)) throw 0;
      const make = (src, names) => { const p = g.createProgram(); for (const [t, s] of [[g.VERTEX_SHADER, CORNERS], [g.FRAGMENT_SHADER, src]]) { const h = g.createShader(t); g.shaderSource(h, s); g.compileShader(h); g.attachShader(p, h); } g.linkProgram(p); if (!g.getProgramParameter(p, g.LINK_STATUS)) throw 0; const u = { p }; for (const n of names) u[n] = g.getUniformLocation(p, n); return u; };
      this.height = make(HEIGHT, ['at', 'right', 'up', 'cap']); this.light = make(LIGHT, ['land', 'fine', 'r', 'rim', 'stop', 'side']); this.fine = 2; this.tried = false; this.W = this.H = 0;
      this.t = g.createTexture(); g.bindTexture(g.TEXTURE_2D, this.t); for (const k of [g.TEXTURE_MIN_FILTER, g.TEXTURE_MAG_FILTER]) g.texParameteri(g.TEXTURE_2D, k, g.NEAREST); this.f = g.createFramebuffer(); g.disable(g.DITHER);
      c.className = 'glass'; c.setAttribute('aria-hidden', 'true'); el.before(c); el.classList.add('onglass'); c.addEventListener('webglcontextlost', () => { c.remove(); el.classList.remove('onglass'); lost(); });
    }
    /* the heights go on a little beyond the window, so that the light on a step reaches its edge */
    size(W, H) { const { c, g, fine, r } = this, rim = this.rim = 3 * r * fine; c.width = this.W = W; c.height = this.H = H; g.texImage2D(g.TEXTURE_2D, 0, g.R16UI, W * fine + 2 * rim, H * fine + 2 * rim, 0, g.RED_INTEGER, g.UNSIGNED_SHORT, null); g.bindFramebuffer(g.FRAMEBUFFER, this.f); g.framebufferTexture2D(g.FRAMEBUFFER, g.COLOR_ATTACHMENT0, g.TEXTURE_2D, this.t, 0); }
    paint(v, stops) {
      const { g, height: A, light: B } = this, W = Math.round(v.w * v.d), H = Math.round(v.h * v.d), r = Math.max(1, Math.round(v.d * 1.4)); if (W !== this.W || H !== this.H || r !== this.r) { this.r = r; this.size(W, H); }
      /* four samples for every point of the screen, where the card has the strength for it. It is asked once */
      if (!this.tried) { this.tried = true; const one = new Uint8Array(4), ask = () => { const t = performance.now(); this.draw(v, stops, W, H, A, B); g.readPixels(0, 0, 1, 1, g.RGBA, g.UNSIGNED_BYTE, one); return performance.now() - t; }; ask(); if (Math.min(ask(), ask()) > 5) { this.fine = 1; this.size(W, H); } }
      this.draw(v, stops, W, H, A, B);
    }
    draw(v, stops, W, H, A, B) {
      const { g, fine, r, rim } = this, w = W * fine + 2 * rim, h = H * fine + 2 * rim, u = x => Math.round((x - Math.floor(x)) * 4294967296) >>> 0, s = v.s * v.d * fine, a = v.y / RISE + (.5 - h / 2) / s / RISE, x = v.x + (.5 - w / 2) / s, da = 1 / s / RISE;
      g.useProgram(A.p); g.bindFramebuffer(g.FRAMEBUFFER, this.f); g.viewport(0, 0, w, h); g.uniform2ui(A.at, u(a), u(1 - a / 2 - x)); g.uniform2ui(A.right, 0, u(-1 / s)); g.uniform2ui(A.up, u(da), u(-da / 2)); g.uniform1i(A.cap, cap(v)); g.drawArrays(g.TRIANGLES, 0, 3);
      g.useProgram(B.p); g.bindFramebuffer(g.FRAMEBUFFER, null); g.viewport(0, 0, W, H); g.uniform1i(B.fine, fine); g.uniform1i(B.r, r); g.uniform1i(B.rim, rim); g.uniform3fv(B.stop, stops.flat().map(q => q / 255));
      /* the distance to each side of the triangle, in points of the screen from the lower left corner */
      const z = v.s * v.d, X = (.5 - v.x) * z + W / 2, Y = (0 - v.y) * z + H / 2, i = v.inset * v.d; g.uniform3fv(B.side, [0, 1, -Y - i, RISE, -.5, -(X - z / 2) * RISE + Y / 2 - i, -RISE, -.5, (X + z / 2) * RISE + Y / 2 - i]); g.drawArrays(g.TRIANGLES, 0, 3);
    }
  }

  class Terrain {
    constructor(el, again) { this.el = el; this.again = again; this.key = this.job = ''; this.buf = null; try { this.card = new Card(el, () => { this.card = null; this.key = ''; again(); }); } catch { this.card = null; } }
    set stops(L) { this.L = L; this.key = this.job = ''; const memo = []; this.ramp = t => memo[t] || (memo[t] = (() => { const u = Math.min(STOPS - 1.001, Math.log2(t) * STEP), i = Math.floor(u), f = u - i; return L[i].map((v, q) => v + (L[i + 1][q] - v) * f); })()); }
    paint(g, v, moving) {
      const key = [v.w, v.h, v.d, v.x, v.y, v.s].join(); if (this.card) { if (key !== this.key) { this.key = key; this.card.paint(v, this.L); } return; }
      if (moving) { this.key = this.job = ''; this.buf = all(this.rows(v, .4)); } else if (key !== this.key && key !== this.job) { this.buf = all(this.rows(v, .4)); this.key = ''; this.sharp(v, key); }
      const z = v.s, X = (.5 - v.x) * z + v.w / 2, Y = v.y * z + v.h / 2, i = v.inset; g.save(); g.beginPath(); g.moveTo(X, Y - z * RISE + 2 * i); g.lineTo(X + z / 2 - i * 2 * RISE, Y - i); g.lineTo(X - z / 2 + i * 2 * RISE, Y - i); g.closePath(); g.clip(); g.imageSmoothingEnabled = true; g.drawImage(this.buf, 0, 0, v.w, v.h); g.restore();
    }
    sharp(v, key) { this.job = key; const it = this.rows(v, Math.min(v.d, 1.5)), go = () => { if (this.job !== key) return; const t = performance.now(); let r; do r = it.next(); while (!r.done && performance.now() - t < 5); if (r.done) { this.buf = r.value; this.key = key; this.job = ''; this.again(); } else requestAnimationFrame(go); }; go(); }
    /* q: points of the drawing for each one of the page */
    * rows(v, q) {
      const cv = document.createElement('canvas'), W = cv.width = Math.max(2, Math.round(v.w * q)), H = cv.height = Math.max(2, Math.round(v.h * q)), g = cv.getContext('2d'), im = g.createImageData(W, H), D = im.data, most = cap(v), T = new Uint16Array(W * H), r = Math.max(1, Math.round(q * 1.4));
      const k = v.s * q, x0 = v.x - v.w * q / 2 / k, y0 = v.y + v.h * q / 2 / k;
      for (let j = 0, o = 0; j < H; j++) { const a = (y0 - (j + .5) / k) / RISE; if (a > 0 && a < 1) for (let i = 0; i < W; i++) { const b = 1 - a - (x0 + (i + .5) / k - a / 2); if (b > 0 && a + b < 1) T[o + i] = Circle.windingReal(a, b, most) || most; } o += W; if (j % 4 === 3) yield; }
      for (let j = 0, o = 0; j < H; j++) {
        for (let i = 0; i < W; i++, o++) {
          const t = T[o]; if (!t) continue; const c = this.ramp(t), up = j >= r && i >= r && T[o - W * r - r] || t, far = j >= 3 * r && i >= 3 * r && T[o - 3 * W * r - 3 * r] || t, dn = j < H - r && i < W - r && T[o + W * r + r] || t;
          let k = 1; if (up > t) k *= .7; else if (far > t) k *= .86; if (up < t) k *= 1.16; if (dn < t) k *= .9; const e = o * 4, l = k > 1 ? 14 : 0; D[e] = c[0] * k + l; D[e + 1] = c[1] * k + l; D[e + 2] = c[2] * k + l; D[e + 3] = 255;
        }
        if (j % 8 === 7) yield;
      }
      g.putImageData(im, 0, 0); return cv;
    }
  }
  const all = it => { let r; while (!(r = it.next()).done); return r.value; };
  Terrain.TOP = (STOPS - 1) / STEP; root.Terrain = Terrain;
})(window);
