/* Solid: a small renderer for physical-looking objects. One WebGL2 context draws every view on the page.
   Pieces are instanced primitives (box, disc, triangle) or meshes. Light comes from many directions, each with its
   own shadow map, so contact shadows and soft light are computed, not painted. */
(function (root) {
  'use strict';
  const TAU = Math.PI * 2, N = 40, KEY = 20, STR = 20, SETS = 8;
  /* untested: no colour here is that dark */ const lin = v => v <= .04045 ? v / 12.92 : Math.pow((v + .055) / 1.055, 2.4);
  const hex = h => [1, 3, 5].map(i => lin(parseInt(h.slice(i, i + 2), 16) / 255));
  const PAL = {
    light: { red: '#e2412b', blue: '#2447d6', sun: '#f4ae12', leaf: '#13825a', pink: '#f2a7b5', sky: '#7fb8ea', bone: '#f6f3ec', ink: '#24262c', wood: '#d6a873', mist: '#c9cdcb' },
    dark: { red: '#ee5038', blue: '#4a6cf5', sun: '#fbbb2a', leaf: '#23a274', pink: '#f4aebb', sky: '#8ac2f2', bone: '#efebe1', ink: '#8c919c', wood: '#d0a26d', mist: '#5a5f69' }
  };
  for (const t in PAL) for (const k in PAL[t]) PAL[t][k] = hex(PAL[t][k]);

  /* ---------- vectors ---------- */
  const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]], add = (a, b) => [a[0] + b[0], a[1] + b[1], a[2] + b[2]], mul = (a, k) => [a[0] * k, a[1] * k, a[2] * k];
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2], cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  const len = a => Math.hypot(a[0], a[1], a[2]), norm = a => mul(a, 1 / (len(a) || 1));
  const axis = (v, a) => { const s = Math.sin(a / 2); v = norm(v); return [v[0] * s, v[1] * s, v[2] * s, Math.cos(a / 2)]; };
  const rot = (q, v) => { const u = [q[0], q[1], q[2]], t = cross(u, v), w = cross(u, add(t, mul(v, q[3]))); return add(v, mul(w, 2)); };
  /* the turn that takes the y axis to direction d */
  const toDir = d => { d = norm(d); if (d[1] < -.99999) return [1, 0, 0, 0]; const q = [d[2], 0, -d[0], 1 + d[1]], l = Math.hypot(...q); return q.map(x => x / l); };
  const mat = (a, b) => { const o = new Float32Array(16); for (let c = 0; c < 4; c++) for (let r = 0; r < 4; r++) for (let k = 0; k < 4; k++) o[c * 4 + r] += a[k * 4 + r] * b[c * 4 + k]; return o; };
  const view = (e, t) => { const z = norm(sub(e, t)), x = norm(cross([0, 1, 0], z)), y = cross(z, x); return new Float32Array([x[0], y[0], z[0], 0, x[1], y[1], z[1], 0, x[2], y[2], z[2], 0, -dot(x, e), -dot(y, e), -dot(z, e), 1]); };
  const ortho = (r, n, f) => new Float32Array([1 / r, 0, 0, 0, 0, 1 / r, 0, 0, 0, 0, -2 / (f - n), 0, 0, 0, -(f + n) / (f - n), 1]);

  /* ---------- templates: [normal, place] per vertex ---------- */
  const grid = (V, I, nu, nv, fn, flip) => { const b = V.length / 6; for (let i = 0; i <= nu; i++) for (let j = 0; j <= nv; j++) V.push(...fn(i, j)); for (let i = 0; i < nu; i++) for (let j = 0; j < nv; j++) { const a = b + i * (nv + 1) + j, c = a + nv + 1; flip ? I.push(a, a + 1, c, c, a + 1, c + 1) : I.push(a, c, a + 1, c, c + 1, a + 1); } };
  function boxT(s) {                                      /* a cube-sphere split along its axes */
    const V = [], I = [], m = 2 * s + 1, co = i => i <= s ? [-Math.tan((1 - i / s) * Math.PI / 4), -1] : [Math.tan((i - s - 1) / s * Math.PI / 4), 1];
    for (let f = 0; f < 3; f++) for (const d of [1, -1]) grid(V, I, m, m, (i, j) => { const [u, su] = co(i), [v, sv] = co(j), n = [0, 0, 0], g = [0, 0, 0]; n[f] = d; n[(f + 1) % 3] = u; n[(f + 2) % 3] = v; g[f] = d; g[(f + 1) % 3] = su; g[(f + 2) % 3] = sv; return [...norm(n), ...g]; }, d < 0);
    return [V, I];
  }
  function discT(a, s) {                                  /* flat round slab with a rounded rim */
    const V = [], I = [], P = [[0, 1, 0, 1]]; for (let k = 0; k <= s; k++) { const t = k / s * Math.PI / 2; P.push([1, 1, Math.sin(t), Math.cos(t)]); } for (let k = 0; k <= s; k++) { const t = k / s * Math.PI / 2; P.push([1, -1, Math.cos(t), -Math.sin(t)]); } P.push([0, -1, 0, -1]);
    grid(V, I, a, P.length - 1, (i, j) => { const t = i / a * TAU, c = Math.cos(t), z = Math.sin(t), [k, y, nr, ny] = P[j]; return [c * nr, ny, z * nr, c * k, y, z * k]; }, false); return [V, I];
  }
  function triT(s, b) {                                   /* rounded triangle: place = (corner, turn 0..1, centre?) */
    const V = [], I = [], P = [[1, 1, 0, 1]]; for (let k = 0; k <= b; k++) { const t = k / b * Math.PI / 2; P.push([0, 1, Math.sin(t), Math.cos(t)]); } for (let k = 0; k <= b; k++) { const t = k / b * Math.PI / 2; P.push([0, -1, Math.cos(t), -Math.sin(t)]); } P.push([1, -1, 0, -1]);
    const m = 3 * (s + 1); grid(V, I, m, P.length - 1, (i, j) => { const q = i % m, [mid, y, nr, ny] = P[j]; return [nr, ny, y, Math.floor(q / (s + 1)), (q % (s + 1)) / s, mid]; }, true); return [V, I];
  }

  /* ---------- shaders ---------- */
  const VS = `#version 300 es
  layout(location=0) in vec3 aN;layout(location=1) in vec3 aS;layout(location=2) in vec4 iP;layout(location=3) in vec4 iQ;layout(location=4) in vec4 iH;layout(location=5) in vec4 iC;layout(location=6) in vec4 iE;
  uniform mat4 uVP;uniform int uKind;uniform float uLayer;centroid out vec3 vP;centroid out vec3 vN;out vec4 vC;out float vG;
  vec3 turn(vec4 q,vec3 v){return v+2.*cross(q.xyz,cross(q.xyz,v)+q.w*v);}
  void main(){vec3 p,n=aN;float r=iP.w;
    if(uKind==0){r=min(r,min(iH.x,min(iH.y,iH.z)));p=aS*(iH.xyz-r)+aN*r;}
    else if(uKind==1){r=min(r,min(iH.x,iH.y));p=vec3(aS.x*(iH.x-r),aS.y*(iH.y-r),aS.z*(iH.x-r))+aN*r;}
    else if(uKind==2){p=aS*iH.xyz;n=normalize(aN/iH.xyz);}
    else{vec2 c[3];c[0]=iH.xy;c[1]=iH.zw;c[2]=iE.xy;int k=int(aS.x+.5);vec2 a=c[k],b=c[(k+1)%3],z=c[(k+2)%3],m=(a+b+z)/3.;
      float h=iE.z;r=min(iP.w,h);
      vec2 e0=normalize(a-z),e1=normalize(b-a),n0=vec2(e0.y,-e0.x),n1=vec2(e1.y,-e1.x);if(dot(n0,m-a)>0.){n0=-n0;}if(dot(n1,m-a)>0.){n1=-n1;}
      float ang=acos(clamp(dot(n0,n1),-1.,1.)),s=sin(ang);vec2 d=s<1e-4?n0:(sin((1.-aS.y)*ang)*n0+sin(aS.y*ang)*n1)/s;
      vec2 q=aS.z>.5?m:a+d*(aN.x*r);p=vec3(q.x,aN.z*(h-r)+aN.y*r,q.y);n=normalize(vec3(d.x*aN.x,aN.y,d.y*aN.x));}
    p=turn(iQ,p)+iP.xyz;vP=p;vN=turn(iQ,n);vC=iC;vG=iE.w;gl_Position=uVP*vec4(p,1.);}`;
  /* Shading must not depend on the place on the screen or on whether something moves: noise or fewer lights in motion would flicker. */
  const FS = `#version 300 es
  precision highp float;precision highp sampler2DArrayShadow;centroid in vec3 vP;centroid in vec3 vN;in vec4 vC;in float vG;out vec4 o;
  uniform sampler2DArrayShadow uS;uniform mat4 uL[${N}];uniform vec3 uD[${N}];uniform vec3 uEye,uKey,uSky,uLow;uniform float uTexel,uMap;uniform int uTaps;
  void main(){vec3 n=normalize(vN),v=normalize(uEye-vP);if(dot(n,v)<0.)n=-n;
    float key=0.,dome=0.,w=0.;
    for(int i=0;i<${N};i++){float d=dot(n,uD[i]);if(i>=${KEY})w+=uD[i].y;if(d<=0.)continue;
      /* the flatter the light, the farther from the surface the test is made: no stripes */
      vec3 l=(uL[i]*vec4(vP+n*uTexel*(1.4+2.6*(1.-d)),1.)).xyz*.5+.5;if(any(greaterThan(abs(l.xy-.5),vec2(.499)))){if(i<${KEY})key+=d;else dome+=d;continue;}
      float s,z=l.z-(i<${KEY}?.0012:.003);if(uTaps<4)s=texture(uS,vec4(l.xy,float(i),z));
      else if(i<${KEY}){/* a wide, soft edge: the twenty lamps melt into one */s=0.;float a=float(i)*2.4;for(int t=0;t<6;t++){float r=sqrt((float(t)+.5)/6.)*.0042;s+=texture(uS,vec4(l.xy+r*vec2(cos(a),sin(a)),float(i),z-.0012));a+=2.39996;}s/=6.;}
      else{vec2 a=vec2(.94,2.3)/uMap,b=vec2(a.y,-a.x);s=(texture(uS,vec4(l.xy+a,float(i),z))+texture(uS,vec4(l.xy-a,float(i),z))+texture(uS,vec4(l.xy+b,float(i),z))+texture(uS,vec4(l.xy-b,float(i),z)))*.25;}
      if(i<${KEY})key+=d*s;else dome+=d*s;}
    key/=${KEY}.;dome/=w;
    vec3 c=vC.rgb;float low=.5-.5*n.y;vec3 L=uKey*key+uSky*dome+uLow*(low*.55+.12)*(.45+.55*dome);
    L+=(c-.3)*dome*.22*uSky;vec3 r=reflect(-v,n);float f=.04+.96*pow(1.-max(dot(n,v),0.),5.),g=vG;
    float box=smoothstep(.93-.25*(1.-g),.985,dot(r,uD[0])),strip=smoothstep(.55,.95,dot(r,normalize(vec3(-.8,.35,-.4))))*.35,up=smoothstep(-.1,1.,r.y);
    vec3 S=(uKey*box*1.5*(.25+.75*min(1.,key*1.4))+uSky*(up*.9+strip)*(.3+.7*dome))*mix(.35,1.,g);
    vec3 col=c*max(L,0.)+S*f*(g*1.35+.25);
    col=col/(1.+col*.07);col=mix(12.92*col,1.055*pow(max(col,0.),vec3(.41667))-.055,step(.0031308,col));
    o=vec4(col,1.);}`;
  /* The shadow on the floor is computed once, as a picture that lies on the floor. ${SETS} sets of ${N} lights go into its four channels, two in each. */
  const FULL = `#version 300 es
  out vec2 vQ;void main(){vQ=vec2(gl_VertexID==1?3.:-1.,gl_VertexID==2?3.:-1.);gl_Position=vec4(vQ,0.,1.);}`;
  const BAKE = `#version 300 es
  precision highp float;precision highp sampler2DArrayShadow;in vec2 vQ;out vec4 o;uniform sampler2DArrayShadow uS;uniform mat4 uL[${N}];uniform vec3 uD[${N}];uniform vec3 uMid;uniform float uReach,uFloor,uShade;
  void main(){vec4 p=vec4(uMid.x+vQ.x*uReach,uFloor,uMid.z+vQ.y*uReach,1.);float key=0.,dome=0.,k=0.,w=0.;
    for(int i=0;i<${N};i++){float d=uD[i].y,s=0.;vec3 l=(uL[i]*p).xyz*.5+.5;
      if(any(greaterThan(abs(l.xy-.5),vec2(.49))))s=1.;else{float a=float(i)*2.4;for(int t=0;t<12;t++){float r=sqrt((float(t)+.5)/12.)*(i<${KEY}?.011:.024);s+=texture(uS,vec4(l.xy+r*vec2(cos(a),sin(a)),float(i),l.z-.002));a+=2.39996;}s/=12.;}
      if(i<${KEY}){key+=d*s;k+=d;}else{dome+=d*s;w+=d;}}
    o=vec4(clamp(1.-uShade*key/k-(1.-uShade)*dome/w,0.,1.));}`;
  const FLOOR = `#version 300 es
  precision highp float;centroid in vec3 vP;out vec4 o;uniform sampler2D uT;uniform vec3 uMid;uniform vec4 uEdge;uniform float uReach,uRad,uGround,uAll;
  void main(){vec2 q=(vP.xz-uMid.xz)/uReach,e=smoothstep(1.,.7,abs(gl_FragCoord.xy-uEdge.xy)/uEdge.zw);float edge=smoothstep(2.5,1.3,length(vP.xz-uMid.xz)/uRad)*e.x*e.y;if(edge<=0.){o=vec4(0.);return;}
    vec4 t=texture(uT,q*.5+.5);float s=mix(t.r,dot(t,vec4(.25)),uAll);s=max(0.,s-.035)*1.036;
    float h=fract(52.9829189*fract(dot(gl_FragCoord.xy,vec2(.06711056,.00583715))))-.5;o=vec4(0.,0.,0.,clamp(s*edge*uGround+h/255.*step(.004,s),0.,1.));}`;

  let lives = 0, gl, lit, flat, U, T = {}, ready = false, maps = {}, sets = [], cv, quad, bake, floor;
  const LOOK = {
    light: { key: [.93, .9, .85], sky: [.3, .32, .35], low: [.2, .2, .2], ground: .46, shade: .6 },
    dark: { key: [1, .95, .88], sky: [.2, .22, .27], low: [.07, .075, .09], ground: .75, shade: .62 }
  };
  const use = x => { gl.useProgram(x.p); U = x.U; };      // lit draws the picture, flat only the depth maps
  function start(strict = false) {
    if (ready) return !!gl; ready = true;
    const again = !!cv; if (!again) cv = document.createElement('canvas'); gl = cv.getContext('webgl2', { alpha: true, antialias: true, premultipliedAlpha: true, powerPreference: 'high-performance', failIfMajorPerformanceCaveat: strict }); /* untested: a computer that cannot draw in space */ if (!gl) return false;
    const make = (fs, vs = VS) => {
      const p = gl.createProgram(), o = {}; for (const [t, s] of [[gl.VERTEX_SHADER, vs], [gl.FRAGMENT_SHADER, fs]]) { const h = gl.createShader(t); gl.shaderSource(h, s); gl.compileShader(h); if (!gl.getShaderParameter(h, gl.COMPILE_STATUS)) /* untested: an alarm for whoever writes a shader */ throw Error(gl.getShaderInfoLog(h)); gl.attachShader(p, h); }
      gl.linkProgram(p); if (!gl.getProgramParameter(p, gl.LINK_STATUS)) /* untested: the same */ throw Error(gl.getProgramInfoLog(p)); return { p, U: new Proxy(o, { get: (o, k) => k in o ? o[k] : o[k] = gl.getUniformLocation(p, k) }) };
    };
    lit = make(FS); flat = make('#version 300 es\nprecision mediump float;out vec4 o;void main(){o=vec4(1.);}'); bake = make(BAKE, FULL); floor = make(FLOOR);
    T.box = tmpl(...boxT(4)); T.lo = tmpl(...boxT(2)); T.disc = tmpl(...discT(56, 4)); T.tri = tmpl(...triT(5, 4));
    quad = [{ k: 'box', p: [0, -.01, 0], h: [40, .01, 40], r: .001, c: 'ink' }];
    /* key light: a wide lamp up and to the left. The rest: an even sky. For an object that shows its front, the lamp stands lower and before it */
    for (const L of [[-.62, 1.15, .5], [-.5, .85, 1]].map(norm)) for (let b = 0, x = norm(cross(L, [0, 1, 0])), y = cross(x, L); b < SETS; b++) {
      const D = []; for (let i = 0; i < KEY; i++) { const r = .17 * Math.sqrt((i + (b + .5) / SETS) / KEY), a = i * 2.39996 + b * 1.7; D.push(!i && !b ? L : norm(add(L, add(mul(x, r * Math.cos(a)), mul(y, r * Math.sin(a)))))); }
      for (let i = 0; i < N - KEY; i++) { const h = .27 + .7 * (i + (b + .5) / SETS) / (N - KEY), a = i * 2.39996 + 1 + b * 1.7, r = Math.sqrt(1 - h * h); D.push([r * Math.cos(a), h, r * Math.sin(a)]); }
      sets.push(D);
    }
    use(lit); gl.uniform1i(U.uS, 0); use(bake); gl.uniform1i(U.uS, 0); use(floor); gl.uniform1i(U.uT, 1); gl.enable(gl.DEPTH_TEST); gl.enable(gl.CULL_FACE);
    if (!again) cv.addEventListener('webglcontextlost', e => { e.preventDefault(); gl = null; });
    /* the browser may take the graphics away, for instance after sleep: start again, at most three times */
    if (!again) cv.addEventListener('webglcontextrestored', () => { if (++lives > 3) return; ready = false; T = {}; maps = {}; sets = []; ground = null; for (const v of views) { v.scene.b = v.scene.floor = null; v.still(true); } });
    return true;
  }
  function tmpl(V, I) { const v = gl.createBuffer(), i = gl.createBuffer(); gl.bindVertexArray(null); gl.bindBuffer(gl.ARRAY_BUFFER, v); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(V), gl.STATIC_DRAW); gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, i); gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, new Uint32Array(I), gl.STATIC_DRAW); return { v, i, n: I.length }; }
  function vao(t, inst) {
    const a = gl.createVertexArray(); gl.bindVertexArray(a); gl.bindBuffer(gl.ARRAY_BUFFER, t.v); for (const k of [0, 1]) { gl.enableVertexAttribArray(k); gl.vertexAttribPointer(k, 3, gl.FLOAT, false, 24, k * 12); }
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, t.i); gl.bindBuffer(gl.ARRAY_BUFFER, inst); for (let k = 0; k < 5; k++) { gl.enableVertexAttribArray(2 + k); gl.vertexAttribPointer(2 + k, 4, gl.FLOAT, false, STR * 4, k * 16); gl.vertexAttribDivisor(2 + k, 1); } gl.bindVertexArray(null); return a;
  }
  function depth(size, slot) {
    const key = size + ':' + slot; if (maps[key]) return maps[key]; const t = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D_ARRAY, t); gl.texStorage3D(gl.TEXTURE_2D_ARRAY, 1, gl.DEPTH_COMPONENT16, size, size, N);
    for (const [k, v] of [[gl.TEXTURE_MIN_FILTER, gl.LINEAR], [gl.TEXTURE_MAG_FILTER, gl.LINEAR], [gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE], [gl.TEXTURE_COMPARE_MODE, gl.COMPARE_REF_TO_TEXTURE], [gl.TEXTURE_COMPARE_FUNC, gl.LEQUAL]]) gl.texParameteri(gl.TEXTURE_2D_ARRAY, k, v);
    return maps[key] = { t, f: gl.createFramebuffer() };
  }

  const KIND = { box: 0, lo: 0, disc: 1, tri: 3 }, Q0 = [0, 0, 0, 1];
  const half = p => p.k === 'tri' ? [Math.max(Math.abs(p.t[0][0]), Math.abs(p.t[1][0]), Math.abs(p.t[2][0])), p.h, Math.max(Math.abs(p.t[0][1]), Math.abs(p.t[1][1]), Math.abs(p.t[2][1]))] : p.k === 'mesh' ? p.m.half.map((v, i) => v * (p.h ? p.h[i] : 1)) : p.k === 'disc' ? [p.h[0], p.h[1], p.h[0]] : p.h;

  /* A scene is a list of pieces: { k, p, q, h, r, c, a, g, o }. o in 0..1 is the order in which they would be put together; drawing does not use it. */
  class Scene {
    constructor(pieces, cam = {}) {
      this.pieces = pieces; this.cam = { yaw: .5, pitch: .62, fov: .36, pad: 1.1, ...cam }; this.b = null; this.version = 0;
      let lo = [9, 9, 9], hi = [-9, -9, -9]; this.pts = [];
      for (const p of pieces) { p.q = p.q || Q0; const h = half(p), o = p.k === 'mesh' ? p.m.c.map((v, i) => v * (p.h ? p.h[i] : 1)) : [0, 0, 0]; for (const s of [[1, 1, 1], [1, 1, -1], [1, -1, 1], [-1, 1, 1], [-1, -1, 1], [-1, 1, -1], [1, -1, -1], [-1, -1, -1]]) { const v = add(p.p, rot(p.q, [o[0] + h[0] * s[0], o[1] + h[1] * s[1], o[2] + h[2] * s[2]])); this.pts.push(v); for (let i = 0; i < 3; i++) { lo[i] = Math.min(lo[i], v[i]); hi[i] = Math.max(hi[i], v[i]); } } }
      this.lo = lo; this.hi = hi; this.mid = mul(add(lo, hi), .5); this.rad = len(sub(hi, lo)) / 2 * 1.02; if (this.cam.floor === undefined) this.cam.floor = lo[1];
      /* from: an object that rests as a flat figure, seen straight on by an eye far away. yaw and pitch are then the pose in which it opens, and the eye comes near */
      const c = this.cam, see = { above: [0, 1.5707], front: [0, .02] }[c.from] || c.from; this.open = null; this.lamp = c.from === 'front' ? SETS : 0; this.lamps = []; c.near = c.fov;
      if (see) { this.open = { yaw: c.yaw - see[0], pitch: c.pitch - see[1], pole: see[1] > 1.5 }; [c.yaw, c.pitch] = see; c.fov = .03; }
      /* the lamps turn with the pose in which it rests, so that every shadow falls to the same side of the picture */
      const k = c.yaw - (see ? 0 : .5), C = Math.cos(k), Z = Math.sin(k);
      /* seen from above, a tall object would throw its shadow out of the picture: then the lamp stands higher, and dimmer, so that what looks up is as bright as ever. The shadow is a fifth of half the object at most */
      const low = Math.min(hi[0] - lo[0], hi[2] - lo[2]) / 10 / (hi[1] - c.floor || /* untested: an object that is flat on the floor */ 1), rise = K => c.pitch > 1.4 ? Math.min(1, low / (K.reduce((s, l) => s + Math.hypot(l[0], l[2]) / l[1], 0) / KEY)) : 1;
      this.light = b => { if (!this.lamps[b]) { const L = sets[this.lamp + b], q = rise(L.slice(0, KEY)); if (!b) this.dim = q < 1 ? L.slice(0, KEY).reduce((s, [x, y, z]) => s + y / norm([x * q, y, z * q])[1], 0) / KEY : 1; this.lamps[b] = L.map(([x, y, z], i) => { const [a, h, l] = i < KEY && q < 1 ? norm([x * q, y, z * q]) : [x, y, z]; return [a * C + l * Z, h, l * C - a * Z]; }); } return this.lamps[b]; };
      /* distance that frames the resting pose */
      this.fit = {};
    }
    frame(asp) {
      const key = asp.toFixed(2); if (this.fit[key]) return this.fit[key];
      const c = this.cam, tan = Math.tan(c.fov / 2), f = [Math.sin(c.yaw) * Math.cos(c.pitch), Math.sin(c.pitch), Math.cos(c.yaw) * Math.cos(c.pitch)]; const x = norm(cross([0, 1, 0], f)), y = cross(f, x); let t = this.mid, d = this.rad / tan * 1.2;
      for (let k = 0; k < 6; k++) { const e = add(t, mul(f, d)); let a = 9, b = -9, g = 9, h = -9; for (const p of this.pts) { const v = sub(p, e), z = -dot(v, f), X = dot(v, x) / z / tan, Y = dot(v, y) / z / tan; a = Math.min(a, X); b = Math.max(b, X); g = Math.min(g, Y); h = Math.max(h, Y); } const s = Math.max((b - a) / 2 / Math.min(asp, 9), (h - g) / 2) * c.pad; t = add(t, add(mul(x, (a + b) / 2 * d * tan), mul(y, (g + h) / 2 * d * tan))); d *= s; }
      const e = add(t, mul(f, d)); let X = 0, Y = 0; for (const p of this.pts) { const v = sub(p, e), z = -dot(v, f) * tan; X = Math.max(X, Math.abs(dot(v, x) / z)); Y = Math.max(Y, Math.abs(dot(v, y) / z)); }
      return this.fit[key] = { t, d, X, Y };
    }
    /* how far it is open in a pose, from 0 to 1: it depends on nothing but the pose */
    opened(yaw, pitch) { const o = this.open; if (!o) return 1; const u = Math.min(1, o.pole ? Math.abs(pitch / o.pitch) : Math.hypot(yaw, pitch) / Math.hypot(o.yaw, o.pitch)); return u * u * (3 - 2 * u); }
    /* write instance data */
    upload(pal) {
      const B = this.b || (this.b = {}), by = {}; for (const p of this.pieces) (by[p.k === 'mesh' ? 'm' + (p.m.id || (p.m.id = ++mid)) : p.k] = by[p.k === 'mesh' ? 'm' + p.m.id : p.k] || []).push(p);
      for (const k in B) B[k].n = 0;
      for (const k in by) {
        const L = by[k], s = B[k] || (B[k] = { buf: gl.createBuffer(), kind: k[0] === 'm' ? 2 : KIND[k], t: k[0] === 'm' ? tmpl(L[0].m.V, L[0].m.I) : T[k] }); if (!s.vao) s.vao = vao(s.t, s.buf);
        const all = L.filter(p => !p.hide), D = s.data && s.data.length >= all.length * STR ? s.data : s.data = new Float32Array(all.length * STR);
        all.forEach((p, i) => {
          const c = pal[p.c], h = p.h, o = i * STR; D[o] = p.p[0]; D[o + 1] = p.p[1]; D[o + 2] = p.p[2]; D[o + 3] = p.r ?? .02; D.set(p.q, o + 4);
          if (k === 'tri') { D[o + 8] = p.t[0][0]; D[o + 9] = p.t[0][1]; D[o + 10] = p.t[1][0]; D[o + 11] = p.t[1][1]; D[o + 16] = p.t[2][0]; D[o + 17] = p.t[2][1]; D[o + 18] = h; }
          else { const H = k[0] === 'm' ? (h || [1, 1, 1]) : k === 'disc' ? [h[0], h[1], 0] : h; D[o + 8] = H[0]; D[o + 9] = H[1]; D[o + 10] = H[2]; D[o + 11] = 0; }
          D[o + 12] = c[0]; D[o + 13] = c[1]; D[o + 14] = c[2]; D[o + 15] = 1; D[o + 19] = p.g ?? .45;
        });
        gl.bindBuffer(gl.ARRAY_BUFFER, s.buf); gl.bufferData(gl.ARRAY_BUFFER, D, gl.DYNAMIC_DRAW); s.n = all.length;
      }
      this.version++;
    }
    draw() { for (const k in this.b) { const s = this.b[k], n = s.n; gl.uniform1i(U.uKind, s.kind); gl.bindVertexArray(s.vao); gl.drawElementsInstanced(gl.TRIANGLES, s.t.n, gl.UNSIGNED_INT, 0, n); } }
    free() { if (!gl || !this.b) return; if (this.floor) { gl.deleteTexture(this.floor.t); gl.deleteFramebuffer(this.floor.f); this.floor = null; } for (const k in this.b) { gl.deleteBuffer(this.b[k].buf); gl.deleteVertexArray(this.b[k].vao); if (this.b[k].kind === 2) { gl.deleteBuffer(this.b[k].t.v); gl.deleteBuffer(this.b[k].t.i); } } this.b = null; }
  }
  let mid = 0;

  /* ---------- one picture ---------- */
  let ground;
  const FLOOR_SIZE = 512;
  /* the depth maps of one set of lights; gives back their matrices */
  function shine(M, map, scene, R, c, b) {
    const Ls = new Float32Array(16 * N); use(flat); gl.activeTexture(gl.TEXTURE0); gl.bindFramebuffer(gl.FRAMEBUFFER, M.f); gl.viewport(0, 0, map, map); gl.bindTexture(gl.TEXTURE_2D_ARRAY, null); gl.disable(gl.BLEND); gl.colorMask(false, false, false, false); gl.enable(gl.POLYGON_OFFSET_FILL); gl.polygonOffset(1.5, 2);
    for (let i = 0; i < N; i++) { const L = mat(ortho(R * 1.04, 0, R * 4), view(add(c, mul(scene.light(b)[i], R * 2)), c)); Ls.set(L, i * 16); gl.framebufferTextureLayer(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, M.t, 0, i); gl.clear(gl.DEPTH_BUFFER_BIT); gl.uniformMatrix4fv(U.uVP, false, L); gl.uniform1f(U.uLayer, i); scene.draw(); }
    gl.disable(gl.POLYGON_OFFSET_FILL); gl.colorMask(true, true, true, true); gl.bindFramebuffer(gl.FRAMEBUFFER, null); return Ls;
  }
  function lay(M, Ls, scene, c, look, b) {
    let F = scene.floor; if (!F) { F = scene.floor = { t: gl.createTexture(), f: gl.createFramebuffer() }; gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, F.t); gl.texStorage2D(gl.TEXTURE_2D, 1, gl.RGBA8, FLOOR_SIZE, FLOOR_SIZE); for (const [k, v] of [[gl.TEXTURE_MIN_FILTER, gl.LINEAR], [gl.TEXTURE_MAG_FILTER, gl.LINEAR], [gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE]]) gl.texParameteri(gl.TEXTURE_2D, k, v); gl.bindFramebuffer(gl.FRAMEBUFFER, F.f); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, F.t, 0); }
    use(bake); gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, null); gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D_ARRAY, M.t); gl.bindFramebuffer(gl.FRAMEBUFFER, F.f); gl.viewport(0, 0, FLOOR_SIZE, FLOOR_SIZE); gl.disable(gl.BLEND); gl.disable(gl.DEPTH_TEST); gl.disable(gl.CULL_FACE); /* the first set shows alone while the others come; the second one of a channel mixes with the first */ if (b) gl.colorMask(b === 4, b % 4 === 1, b % 4 === 2, b % 4 === 3); if (b > 3) { gl.enable(gl.BLEND); gl.blendColor(0, 0, 0, .5); gl.blendFunc(gl.CONSTANT_ALPHA, gl.ONE_MINUS_CONSTANT_ALPHA); }
    gl.uniformMatrix4fv(U['uL[0]'], false, Ls); gl.uniform3fv(U['uD[0]'], scene.light(b).flat()); gl.uniform3fv(U.uMid, c); gl.uniform1f(U.uReach, scene.rad * 2.5); gl.uniform1f(U.uFloor, scene.cam.floor); gl.uniform1f(U.uShade, look.shade); gl.bindVertexArray(null); gl.drawArrays(gl.TRIANGLES, 0, 3);
    gl.colorMask(true, true, true, true); gl.enable(gl.DEPTH_TEST); gl.enable(gl.CULL_FACE); gl.bindFramebuffer(gl.FRAMEBUFFER, null);
  }
  /* how much smaller an object has to be drawn in this pose, so that no corner of it leaves the canvas or comes close to the words above and below: 1 at rest. X and Y are the room there is */
  const room = (scene, V, t, X, Y) => { let k = 1; for (const [x, y, z] of scene.pts) { const d = t / -(V[2] * x + V[6] * y + V[10] * z + V[14]), a = Math.abs(V[0] * x + V[4] * y + V[8] * z + V[12]) * d, b = Math.abs(V[1] * x + V[5] * y + V[9] * z + V[13]) * d; k = Math.min(k, X / a, Y / b); } return k; };
  /* keep: the whole object stays in sight in every pose. wide: the pieces come from outside. steps: one set of floor lights per call, so that no frame is late */
  function paint(ctx, scene, { w, h, yaw = 0, pitch = 0, zoom = 1, dark = false, map = 512, slot = 0, fresh = false, pan = 0, wide = false, steps = false, taps = 4, keep = false, edge = null }) {
    if (!start()) return false; const theme = dark ? 'dark' : 'light', look = LOOK[theme], pal = PAL[theme];
    if (cv.width < w || cv.height < h) { cv.width = Math.max(cv.width, w); cv.height = Math.max(cv.height, h); }
    const stale = fresh || !scene.b || scene.theme !== theme; if (stale) { scene.upload(pal); scene.theme = theme; scene.laid = 0; }
    const M = depth(map, slot), R = scene.rad * (wide ? 1.35 : 1), c = scene.mid;
    if (stale || M.last !== scene || M.R !== R) { scene.L = shine(M, map, scene, R, c, 0); M.last = scene; M.R = R; }
    if (scene.cam.floor !== null) {
      if (!scene.laid) { lay(M, scene.L, scene, c, look, 0); scene.laid = 1; if (steps) steps = 0; }
      if (steps !== 0) for (const to = steps ? Math.min(SETS, scene.laid + 1) : SETS; scene.laid < to; scene.laid++) { const m = depth(512, 'floor'); lay(m, shine(m, 512, scene, scene.rad, c, scene.laid), scene, c, look, scene.laid); }
    }
    use(lit); gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D_ARRAY, M.t); gl.uniformMatrix4fv(U['uL[0]'], false, scene.L); gl.uniform1f(U.uLayer, -1); gl.uniform3fv(U['uD[0]'], scene.light(0).flat()); gl.uniform1f(U.uTexel, 2 * R / map); gl.uniform1f(U.uMap, map); gl.uniform1i(U.uTaps, taps);
    const cam = scene.cam, asp = w / h, F = scene.frame(1.065), fit = 1 / Math.max(F.X / (asp * (1 - Math.abs(pan) * .96)), F.Y) / cam.pad, Y = cam.yaw + yaw, P = Math.max(.02, Math.min(1.5707, cam.pitch + pitch)), far = Math.tan(cam.fov / 2), apart = scene.opened(yaw, pitch), tan = far + (Math.tan(cam.near / 2) - far) * apart, d = F.d / zoom * far / tan, e = add(F.t, [Math.sin(Y) * Math.cos(P) * d, Math.sin(P) * d, Math.cos(Y) * Math.cos(P) * d]);
    const n = Math.max(.02, d - scene.rad * 3 - 1), f = d + 60, V = view(e, F.t), t0 = fit / tan, t = keep ? t0 * room(scene, V, t0, asp * (1 - Math.abs(pan)) - .02, .92) : t0, pr = new Float32Array([t / asp, 0, 0, 0, 0, t, 0, 0, pan, 0, -(f + n) / (f - n), -1, 0, 0, -2 * f * n / (f - n), 0]);
    const VP = scene.VP = mat(pr, V); gl.viewport(0, 0, w, h); gl.enable(gl.SCISSOR_TEST); gl.scissor(0, 0, w, h); gl.clearColor(0, 0, 0, 0); gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT); gl.disable(gl.SCISSOR_TEST);
    gl.uniformMatrix4fv(U.uVP, false, VP); gl.uniform3fv(U.uEye, e); gl.uniform3fv(U.uKey, mul(look.key, scene.dim)); gl.uniform3fv(U.uSky, look.sky); gl.uniform3fv(U.uLow, look.low);
    gl.disable(gl.BLEND); scene.draw(); gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
    if (cam.floor !== null) {
      if (!ground) { ground = new Scene(quad); ground.upload(pal); } const G = ground.b.box, q = new Float32Array(G.data); q[1] = cam.floor - .0105; if (G.y !== q[1]) { G.y = q[1]; gl.bindBuffer(gl.ARRAY_BUFFER, G.buf); gl.bufferData(gl.ARRAY_BUFFER, q, gl.DYNAMIC_DRAW); }
      use(floor); gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, scene.floor.t); gl.uniformMatrix4fv(U.uVP, false, VP); gl.uniform1f(U.uLayer, -1); gl.uniform3fv(U.uMid, c); /* the shadow fades out before the end of the smallest canvas that the object would need, so that it is never cut and is the same at any size. edge: the middle and the half sizes of another box */ const u = Math.min(h, h * fit * cam.pad * F.Y) / 2; gl.uniform4f(U.uEdge, ...(edge || [w / 2 * (1 - pan), h / 2, wide ? u * Math.max(1, F.X / F.Y) : w / 2, wide ? u : h / 2])); gl.uniform1f(U.uReach, scene.rad * 2.5); gl.uniform1f(U.uRad, scene.rad); /* the shadow of a flat figure is light: it grows with the opening */ gl.uniform1f(U.uGround, look.ground * (scene.open && scene.open.pole ? .4 + .6 * apart : 1)); gl.uniform1f(U.uAll, scene.laid < SETS ? 0 : 1); ground.draw(); use(lit);
    }
    ctx.clearRect(0, 0, w, h); ctx.drawImage(cv, 0, cv.height - h, w, h, 0, 0, w, h); return true;
  }

  /* ---------- meshes ---------- */
  const mesh = (V, I) => { const lo = [9, 9, 9], hi = [-9, -9, -9]; for (let i = 0; i < V.length; i += 6) for (let k = 0; k < 3; k++) { lo[k] = Math.min(lo[k], V[i + 3 + k]); hi[k] = Math.max(hi[k], V[i + 3 + k]); } 
    /* turn every triangle so that it faces the way its normals point */
    for (let t = 0; t < I.length; t += 3) { const [a, b, c] = [I[t] * 6, I[t + 1] * 6, I[t + 2] * 6], P = i => [V[i + 3], V[i + 4], V[i + 5]], n = cross(sub(P(b), P(a)), sub(P(c), P(a))); let d = 0; for (let k = 0; k < 3; k++) d += n[k] * (V[a + k] + V[b + k] + V[c + k]); if (d < 0) { I[t + 1] = c / 6; I[t + 2] = b / 6; } }
    return { V, I, half: mul(sub(hi, lo), .5), c: mul(add(lo, hi), .5) }; };
  function tube(P, r, { closed = false, sides = 12, flat = 1 } = {}) {
    const V = [], I = [], m = P.length, tan = i => norm(sub(P[closed ? (i + 1) % m : Math.min(m - 1, i + 1)], P[closed ? (i + m - 1) % m : Math.max(0, i - 1)])), F = []; let x = null;
    for (let i = 0; i < m; i++) { const t = tan(i); if (!x) x = Math.abs(t[1]) < .9 ? [0, 1, 0] : [1, 0, 0]; x = norm(sub(x, mul(t, dot(x, t)))); F.push([P[i], x, cross(t, x), t]); }
    const ring = ([p, a, b], k, rr, n, tilt) => { const s = k / sides * TAU, d = add(mul(a, Math.cos(s) * flat), mul(b, Math.sin(s))), e = norm(add(mul(a, Math.cos(s) / flat), mul(b, Math.sin(s)))); return [...(n ? norm(add(mul(e, 1 - tilt), mul(n, tilt))) : e), ...add(p, mul(d, rr))]; };
    if (closed) F.push(F[0]); const cap = (f, d) => { const L = []; for (let j = 0; j <= 4; j++) { const a = j / 4 * Math.PI / 2; L.push([[add(f[0], mul(f[3], d * r * Math.cos(a))), f[1], f[2]], r * Math.sin(a), Math.cos(a), mul(f[3], d)]); } return L; };
    const rows = [...(closed ? [] : cap(F[0], -1)), ...F.map(f => [f, r, 0, null]), ...(closed ? [] : cap(F[F.length - 1], 1).reverse())];
    grid(V, I, rows.length - 1, sides, (i, k) => { const [f, rr, tilt, n] = rows[i]; return ring(f, k, rr, n, tilt); }, false); return mesh(V, I);
  }
  const lathe = (P, a = 72, arc = 1, from = 0) => { const V = [], I = [], m = P.length; grid(V, I, a, m - 1, (i, j) => { const t = (from + i / a * arc) * TAU, [r, y] = P[j], A = P[Math.max(0, j - 1)], B = P[Math.min(m - 1, j + 1)], d = Math.hypot(B[0] - A[0], B[1] - A[1]) || 1, nr = (A[1] - B[1]) / d, ny = (B[0] - A[0]) / d; return [Math.sin(t) * nr, ny, -Math.cos(t) * nr, Math.sin(t) * r, y, -Math.cos(t) * r]; }, false); return mesh(V, I); };
  /* a flat ring section with rounded edges, lying on y = -h..h */
  function band(r0, r1, h, b, from = 0, arc = 1, a = 96) {
    const P = [], q = (cx, cy, s) => { for (let k = 0; k <= 4; k++) { const t = (s + k / 4) * Math.PI / 2; P.push([cx + Math.cos(t) * b, cy + Math.sin(t) * b, Math.cos(t), Math.sin(t)]); } }; q(r1 - b, h - b, 0); q(r0 + b, h - b, 1); q(r0 + b, -h + b, 2); q(r1 - b, -h + b, 3); P.push(P[0]);
    const V = [], I = []; grid(V, I, a, P.length - 1, (i, j) => { const t = (from + i / a * arc) * TAU, [r, y, nr, ny] = P[j]; return [Math.sin(t) * nr, ny, -Math.cos(t) * nr, Math.sin(t) * r, y, -Math.cos(t) * r]; }, true);
    if (arc < 1) for (const [t, d] of [[from, -1], [from + arc, 1]]) { const s = Math.sin(t * TAU), c = -Math.cos(t * TAU), nx = Math.cos(t * TAU) * d, nz = Math.sin(t * TAU) * d, o = V.length / 6; V.push(nx, 0, nz, s * (r0 + r1) / 2, 0, c * (r0 + r1) / 2); for (const p of P) V.push(nx, 0, nz, s * p[0], p[1], c * p[0]); for (let k = 1; k < P.length; k++) d > 0 ? I.push(o, o + k + 1, o + k) : I.push(o, o + k, o + k + 1); }
    return mesh(V, I);
  }
  /* a slab over a grid: top(x, z) gives the height, down to the floor */
  function sheet(nu, nv, fn, thick) {
    const V = [], I = [], P = (i, j) => fn(i / nu, j / nv), nrm = (i, j) => { const a = sub(P(Math.min(nu, i + 1), j), P(Math.max(0, i - 1), j)), b = sub(P(i, Math.min(nv, j + 1)), P(i, Math.max(0, j - 1))); return norm(cross(b, a)); };
    grid(V, I, nu, nv, (i, j) => [...nrm(i, j), ...P(i, j)], true); grid(V, I, nu, nv, (i, j) => { const n = nrm(i, j); return [...mul(n, -1), ...sub(P(i, j), mul(n, thick))]; }, false);
    const side = (m, at, out, flip) => grid(V, I, m, 1, (k, s) => { const [i, j] = at(k), n = nrm(i, j); return [...out(i, j), ...sub(P(i, j), mul(n, s * thick))]; }, flip);
    const du = (i, j) => norm(sub(P(Math.min(nu, i + 1), j), P(Math.max(0, i - 1), j))), dv = (i, j) => norm(sub(P(i, Math.min(nv, j + 1)), P(i, Math.max(0, j - 1))));
    side(nu, k => [k, 0], (i, j) => mul(dv(i, j), -1), false); side(nu, k => [k, nv], dv, true); side(nv, k => [0, k], (i, j) => mul(du(i, j), -1), true); side(nv, k => [nu, k], du, false); return mesh(V, I);
  }
  /* the region between two curves, P = [x, low, high], cut from a board of the given half thickness. The rounding of its edges goes
     straight up and down, so that both faces and both ends stay flat and meet, however steep the curve is */
  function wall(P, h, b = .012) {
    const V = [], I = [], m = P.length - 1, slope = (i, k) => { const A = P[Math.max(0, i - 1)], B = P[Math.min(m, i + 1)]; return (B[k] - A[k]) / (B[0] - A[0] || 1); }, prof = []; for (const s of [-1, 1]) for (let k = 0; k <= 4; k++) { const a = (s < 0 ? k : 4 - k) / 4 * Math.PI / 2; prof.push([Math.sin(a), s * Math.cos(a), s]); }
    const n = prof.length - 1, at = (i, k, j) => { const [y, z, s] = prof[j]; return [P[i][0], P[i][k] + (k === 2 ? -1 : 1) * b * (1 - y), s * (h - b) + z * b]; };
    for (const [k, s] of [[2, 1], [1, -1]]) grid(V, I, m, n, (i, j) => { const [y, z] = prof[j]; return [...norm([-slope(i, k) * s * y, s * y, z]), ...at(i, k, j)]; }, s < 0);
    for (const [j, d] of [[0, -1], [n, 1]]) grid(V, I, m, 1, (i, u) => [0, 0, d, ...at(i, u ? 2 : 1, j)], d < 0);
    for (const [i, d] of [[0, -1], [m, 1]]) grid(V, I, n, 1, (j, u) => [d, 0, 0, ...at(i, u ? 2 : 1, j)], d > 0); return mesh(V, I);
  }
  /* a flat plate from an outline that winds around the point `mid` (star-shaped), with a small rounded edge */
  function plate(O, h, b = .012) {
    const m = O.length, c = [O.reduce((s, p) => s + p[0], 0) / m, O.reduce((s, p) => s + p[1], 0) / m]; let area = 0; O.forEach((p, i) => { const q = O[(i + 1) % m]; area += p[0] * q[1] - q[0] * p[1]; }); if (area < 0) O = [...O].reverse();
    const N2 = O.map((p, i) => { const q = O[(i + 1) % m], d = Math.hypot(q[0] - p[0], q[1] - p[1]) || 1; return [(q[1] - p[1]) / d, -(q[0] - p[0]) / d]; }), V = [], I = [], prof = []; for (let k = 0; k <= 3; k++) { const t = k / 3 * Math.PI / 2; prof.push([Math.sin(t), h - b + b * Math.cos(t), Math.cos(t)]); } for (let k = 0; k <= 3; k++) { const t = k / 3 * Math.PI / 2; prof.push([Math.cos(t), -h + b - b * Math.sin(t), -Math.sin(t)]); }
    const vt = O.map((p, i) => { const a = N2[(i + m - 1) % m], n = N2[i], s = [a[0] + n[0], a[1] + n[1]], l = Math.hypot(...s) || 1 /* untested: an outline that turns back on itself */, smooth = (a[0] * n[0] + a[1] * n[1]) > .8; return { p, s: [s[0] / l, s[1] / l], k: Math.min(3, 2 / l), smooth }; });
    for (let i = 0; i < m; i++) { const A = vt[i], B = vt[(i + 1) % m], n = N2[i]; grid(V, I, 1, prof.length - 1, (e, j) => { const q = e ? B : A, [r, y, ny] = prof[j], d = q.smooth ? q.s : n, o = (1 - r) * b * q.k; return [d[0] * r, ny, d[1] * r, q.p[0] - q.s[0] * o, y, q.p[1] - q.s[1] * o]; }, false); }
    for (const s of [1, -1]) { const o = V.length / 6; V.push(0, s, 0, c[0], s * h, c[1]); for (const q of vt) V.push(0, s, 0, q.p[0] - q.s[0] * b * q.k, s * h, q.p[1] - q.s[1] * b * q.k); for (let i = 0; i < m; i++) s > 0 ? I.push(o, o + 1 + (i + 1) % m, o + 1 + i) : I.push(o, o + 1 + i, o + 1 + (i + 1) % m); }
    return mesh(V, I);
  }

  /* ---------- a view on the page: rests, turns under the pointer, can be dragged ---------- */
  const calm = matchMedia('(prefers-reduced-motion: reduce)');
  const isDark = () => (document.documentElement.dataset.theme || (matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light')) === 'dark';
  const views = new Set();
  class View {
    constructor(el, make, opt = {}) {
      this.el = el; this.ctx = el.getContext('2d'); this.make = make; this.o = { map: 512, dpr: 2, zoom: 1, sway: .3, lift: .12, ...opt }; this.y = this.p = this.vy = this.vp = this.ty = this.tp = 0; this.taps = 4; this.raf = 0; views.add(this);
    }
    get scene() { return this.s || (this.s = this.make()); }
    size() { const d = Math.min(devicePixelRatio, this.o.dpr), w = Math.round(this.el.clientWidth * d), h = Math.round(this.el.clientHeight * d); if (w && h && (this.el.width !== w || this.el.height !== h)) { this.el.width = w; this.el.height = h; return true; } return false; }
    still(fresh, steps = false) { this.size(); if (!this.el.width) return; paint(this.ctx, this.scene, { w: this.el.width, h: this.el.height, keep: true, yaw: this.y, pitch: this.p, zoom: this.o.zoom, dark: isDark(), map: this.o.map, slot: this.o.slot, wide: !!this.o.wide, steps, taps: this.taps, pan: this.o.pan(), fresh }); }
    wake() { if (!this.raf) { this.last = performance.now(); this.raf = requestAnimationFrame(t => this.step(t)); } }
    step(now) {
      this.raf = 0; const raw = (now - this.last) / 1000, dt = Math.min(.04, raw); this.last = now; let busy = false;
      /* it opens and closes slowly; under the hand it follows at once */
      const k = this.scene.open && !this.held ? 24 : 70, c = k < 70 ? 9.8 : 15; this.vy += ((this.ty - this.y) * k - this.vy * c) * dt; this.vp += ((this.tp - this.p) * k - this.vp * c) * dt; this.y += this.vy * dt; this.p += this.vp * dt;
      if (Math.abs(this.ty - this.y) + Math.abs(this.tp - this.p) + Math.abs(this.vy) + Math.abs(this.vp) > .002) busy = true; else { this.y = this.ty; this.p = this.tp; }
      /* a slow machine gets plainer shadows, then fewer pixels */
      this.slow = busy ? Math.max(0, (this.slow || 0) + (raw > .0215 && raw < .25 ? 1 : -1)) : 0; if (this.slow > 10) { this.slow = 0; if (this.taps > 1) this.taps = 1; else if (this.o.dpr > 1.3) this.o.dpr = 1.25; else if (this.o.map > 512) this.o.map = 512; }
      this.still(false, true); if (busy) this.wake();
    }
    aim(x, y) { const o = this.scene.open; if (o && calm.matches) return; this.ty = x * this.o.sway + (o ? o.yaw : 0); this.tp = y * this.o.lift + (o ? o.pitch : 0); this.wake(); }
    /* a hand that takes a flat figure opens it */
    grasp() { const o = this.scene.open; if (o && !this.held && !this.ty && !this.tp) { this.ty = o.yaw; this.tp = o.pitch; } this.held = true; this.wake(); }
    rest() { this.ty = this.tp = 0; this.wake(); }
  }
  root.Solid = { Scene, View, paint, start, tube, lathe, band, sheet, wall, plate, mesh, axis, rot, toDir, isDark, calm, PAL, TAU, SETS, v: { add, sub, mul, dot, cross, len, norm }, /* false without a graphics card: there every frame would be drawn by the processor */ get ok() { return start(true); }, sync() { gl.readPixels(0, 0, 1, 1, gl.RGBA, gl.UNSIGNED_BYTE, new Uint8Array(4)); } };
})(this);
