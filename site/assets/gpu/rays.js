/* Rays that meet triangles, for a card without hardware for it. A tree of boxes, four to a node, is built once for each mesh that keeps its shape (here, in the
   processor), and a small tree over the pieces, wherever they stand, is built again for each picture. The walk is written once, in WGSL, for every experience. */
(function () {
  'use strict';
  const EMPTY = 0xffffffff, LEAF = 0x80000000, BINS = 12, NODE = 28; // numbers in a node: six rows of four sides, and four children
  /* boxes: six numbers each, min then max. Gives back the order of the things and a tree of two, by the surface heuristic */
  function split(boxes, n, most) {
    const order = new Uint32Array(n), mid = new Float32Array(n * 3), nodes = []; for (let i = 0; i < n; i++) { order[i] = i; for (let k = 0; k < 3; k++) mid[i * 3 + k] = (boxes[i * 6 + k] + boxes[i * 6 + 3 + k]) / 2; }
    const bound = (a, b) => { const o = [1e9, 1e9, 1e9, -1e9, -1e9, -1e9]; for (let i = a; i < b; i++) { const q = order[i] * 6; for (let k = 0; k < 3; k++) { if (boxes[q + k] < o[k]) o[k] = boxes[q + k]; if (boxes[q + 3 + k] > o[3 + k]) o[3 + k] = boxes[q + 3 + k]; } } return o; };
    const area = b => { const x = b[3] - b[0], y = b[4] - b[1], z = b[5] - b[2]; return x < 0 ? 0 : x * y + y * z + z * x; }, count = new Int32Array(BINS), bb = new Float32Array(BINS * 6), left = new Float32Array(BINS), grow = (o, at) => { for (let k = 0; k < 3; k++) { if (bb[at + k] < o[k]) o[k] = bb[at + k]; if (bb[at + 3 + k] > o[3 + k]) o[3 + k] = bb[at + 3 + k]; } };
    const make = (a, b) => {
      const box = bound(a, b), id = nodes.push({ box, a, b, l: -1, r: -1 }) - 1, m = b - a; if (m <= 1) return id;
      const lo = [1e9, 1e9, 1e9], hi = [-1e9, -1e9, -1e9]; for (let i = a; i < b; i++) for (let k = 0; k < 3; k++) { const v = mid[order[i] * 3 + k]; if (v < lo[k]) lo[k] = v; if (v > hi[k]) hi[k] = v; }
      let best = m <= most ? m * area(box) : 1e30, axis = -1, cut = 0;
      for (let k = 0; k < 3; k++) {
        const w = hi[k] - lo[k]; if (w < 1e-9) continue; const f = BINS * .9999 / w; count.fill(0); for (let i = 0; i < BINS * 6; i++) bb[i] = i % 6 < 3 ? 1e9 : -1e9;
        for (let i = a; i < b; i++) { const o = order[i], c = (mid[o * 3 + k] - lo[k]) * f | 0; count[c]++; for (let j = 0; j < 3; j++) { if (boxes[o * 6 + j] < bb[c * 6 + j]) bb[c * 6 + j] = boxes[o * 6 + j]; if (boxes[o * 6 + 3 + j] > bb[c * 6 + 3 + j]) bb[c * 6 + 3 + j] = boxes[o * 6 + 3 + j]; } }
        let q = [1e9, 1e9, 1e9, -1e9, -1e9, -1e9], n_ = 0; for (let i = 0; i < BINS - 1; i++) { grow(q, i * 6); n_ += count[i]; left[i] = n_ ? n_ * area(q) : 1e30; } q = [1e9, 1e9, 1e9, -1e9, -1e9, -1e9]; n_ = 0;
        for (let i = BINS - 1; i > 0; i--) { grow(q, i * 6); n_ += count[i]; if (!n_) continue; const c = left[i - 1] + n_ * area(q) + area(box) * .8; if (c < best) { best = c; axis = k; cut = i; } }
      }
      let h = a; if (axis < 0) { if (m <= most) return id; h = a + (m >> 1); } else { const f = BINS * .9999 / (hi[axis] - lo[axis]); let i = a, j = b - 1; while (i <= j) { if (((mid[order[i] * 3 + axis] - lo[axis]) * f | 0) < cut) i++; else { const t = order[i]; order[i] = order[j]; order[j--] = t; } } h = i; if (h === a || h === b) h = a + (m >> 1); }
      const l = make(a, h), r = make(h, b); nodes[id].l = l; nodes[id].r = r; return id;
    };
    make(0, n); return { order, nodes };
  }
  /* four to a node: the widest child opens first. at: how the things of a leaf are numbered; node0: where these nodes will lie among the others */
  function widen({ nodes }, leaf, node0 = 0) {
    const out = [], area = b => { const x = b[3] - b[0], y = b[4] - b[1], z = b[5] - b[2]; return x * y + y * z + z * x; }, put = i => {
      const id = out.push(null) - 1, K = nodes[i].l < 0 ? [i] : [nodes[i].l, nodes[i].r]; for (;;) { let w = -1, a = -1; if (K.length < 4) K.forEach((k, j) => { if (nodes[k].l >= 0 && area(nodes[k].box) > a) { a = area(nodes[k].box); w = j; } }); if (w < 0) break; const k = K[w]; K.splice(w, 1, nodes[k].l, nodes[k].r); }
      const n = { box: [], kid: [] }; out[id] = n; for (const k of K) { n.box.push(nodes[k].box); n.kid.push(nodes[k].l < 0 ? leaf(nodes[k].a, nodes[k].b - nodes[k].a) : -1); } K.forEach((k, j) => { if (n.kid[j] < 0) n.kid[j] = put(k) + node0; }); return id; };
    put(0); const f = new Float32Array(out.length * NODE), u = new Uint32Array(f.buffer); out.forEach((n, i) => { const o = i * NODE; for (let j = 0; j < 4; j++) { const b = n.box[j]; for (let k = 0; k < 3; k++) { f[o + k * 8 + j] = b ? b[k] : 1e30; f[o + k * 8 + 4 + j] = b ? b[k + 3] : 1e30; } u[o + 24 + j] = b ? n.kid[j] : EMPTY; } }); return f;
  }
  /* a mesh: points (three numbers each) and triangles. Gives its nodes and its triangles in the order of the leaves: a corner, two edges, and which triangle it was */
  function mesh(points, all, runs = [0, all.length], node0 = 0, tri0 = 0) {
    /* runs: which stretches of the list belong to it: first, how many, first, how many … */ let n = 0; for (let i = 1; i < runs.length; i += 2) n += runs[i] / 3; const index = new Uint32Array(n * 3), name = new Uint32Array(n); for (let i = 0, k = 0; i < runs.length; i += 2) for (let j = 0; j < runs[i + 1]; j++, k++) { index[k] = all[runs[i] + j]; if (k % 3 === 0) name[k / 3] = (runs[i] + j) / 3; }
    const from = 0, boxes = new Float32Array(n * 6); for (let i = 0; i < n; i++) for (let k = 0; k < 3; k++) { const a = points[index[from + i * 3] * 3 + k], b = points[index[from + i * 3 + 1] * 3 + k], c = points[index[from + i * 3 + 2] * 3 + k]; boxes[i * 6 + k] = Math.min(a, b, c); boxes[i * 6 + 3 + k] = Math.max(a, b, c); }
    const S = split(boxes, n, 2), nodes = widen(S, (a, m) => (LEAF | m - 1 << 28 | a + tri0) >>> 0, node0), tris = new Float32Array(n * 12), id = new Uint32Array(tris.buffer);
    for (let i = 0; i < n; i++) { const t = from + S.order[i] * 3, A = index[t] * 3, B = index[t + 1] * 3, C = index[t + 2] * 3, o = i * 12; for (let k = 0; k < 3; k++) { tris[o + k] = points[A + k]; tris[o + 4 + k] = points[B + k] - points[A + k]; tris[o + 8 + k] = points[C + k] - points[A + k]; } id[o + 3] = name[S.order[i]]; }
    return { nodes, tris, box: S.nodes[0].box };
  }
  /* the pieces, each with its number, the box of its mesh and where it stands (a matrix of sixteen numbers, by columns) */
  function pieces(L) {
    const n = L.length, boxes = new Float32Array(n * 6); L.forEach(({ box: b, at: m }, i) => { for (let k = 0; k < 3; k++) { let lo = m[12 + k], hi = lo; for (let j = 0; j < 3; j++) { const x = m[j * 4 + k] * b[j], y = m[j * 4 + k] * b[j + 3]; lo += Math.min(x, y); hi += Math.max(x, y); } boxes[i * 6 + k] = lo; boxes[i * 6 + 3 + k] = hi; } });
    const S = split(boxes, n, 1); return widen(S, a => (LEAF | L[S.order[a]].id) >>> 0);
  }
  const back = m => { /* the way back into a piece */ const [a, b, c, , d, e, f, , g, h, i, , x, y, z] = m, A = e * i - f * h, B = f * g - d * i, C = d * h - e * g, D = 1 / (a * A + b * B + c * C), o = [A * D, (c * h - b * i) * D, (b * f - c * e) * D, 0, B * D, (a * i - c * g) * D, (c * d - a * f) * D, 0, C * D, (b * g - a * h) * D, (a * e - b * d) * D, 0]; return [...o, -(o[0] * x + o[4] * y + o[8] * z), -(o[1] * x + o[5] * y + o[9] * z), -(o[2] * x + o[6] * y + o[10] * z), 1]; };

  /* ---- the walk. The host gives four lists: tops (the tree of the pieces), nodes, tris and pieces. trace() finds the nearest; blocked() only whether something is there.
     The memory of the walk is private to the module: a list inside a function is wiped at every call ---- */
  const TYPES = `
struct Box4{x0:vec4f,x1:vec4f,y0:vec4f,y1:vec4f,z0:vec4f,z1:vec4f,kid:vec4u}
struct Tri{a:vec3f,id:u32,b:vec3f,p1:u32,c:vec3f,p2:u32}
struct Hit{t:f32,u:f32,v:f32,tri:u32,piece:u32}`, WALK = `
var<private> pile:array<u32,48>;
var<private> dist:array<f32,48>;
fn near4(n:ptr<storage,Box4,read>,o:vec3f,i:vec3f,far:f32)->vec4f{let ax=(n.x0-o.x)*i.x;let bx=(n.x1-o.x)*i.x;let ay=(n.y0-o.y)*i.y;let by=(n.y1-o.y)*i.y;let az=(n.z0-o.z)*i.z;let bz=(n.z1-o.z)*i.z;
let lo=max(max(min(ax,bx),min(ay,by)),max(min(az,bz),vec4f(0)));let hi=min(min(max(ax,bx),max(ay,by)),min(max(az,bz),vec4f(far)));return select(vec4f(1e30),lo,lo<=hi*1.0000004);}
fn safe(d:vec3f)->vec3f{return 1./select(d,select(vec3f(-1e-12),vec3f(1e-12),d>=vec3f(0)),abs(d)<vec3f(1e-12));}
fn walk(o0:vec3f,d0:vec3f,far:f32,any:bool,mask:u32)->Hit{var h=Hit(far,0.,0.,${EMPTY}u,${EMPTY}u);var o=o0;var d=d0;var i=safe(d0);let i0=i;var top=0;var base=-1;var at=0u;var who=0u;
for(var guard=0;guard<2048;guard++){
var c=vec4f();var kid=vec4u();
if(base<0){let n=&tops[at];c=near4(n,o,i,h.t);kid=n.kid;}else{let n=&nodes[at];c=near4(n,o,i,h.t);kid=n.kid;}
/* the nearest goes first; the others wait, the farthest at the bottom */
if(c.x>c.y){c=c.yxzw;kid=kid.yxzw;}if(c.z>c.w){c=c.xywz;kid=kid.xywz;}if(c.x>c.z){c=c.zyxw;kid=kid.zyxw;}if(c.y>c.w){c=c.xwzy;kid=kid.xwzy;}if(c.y>c.z){c=c.xzyw;kid=kid.xzyw;}
if(c.w<1e29){pile[top]=kid.w;dist[top]=c.w;top++;}if(c.z<1e29){pile[top]=kid.z;dist[top]=c.z;top++;}if(c.y<1e29){pile[top]=kid.y;dist[top]=c.y;top++;}if(c.x<1e29){pile[top]=kid.x;dist[top]=c.x;top++;}
loop{if(top==0){return h;}if(top==base){base=-1;o=o0;d=d0;i=i0;continue;}top--;if(dist[top]>=h.t){continue;}let k=pile[top];if(k<${LEAF}u){at=k;break;}
if(base<0){let p=&pieces[k&0x7fffffffu];if((p.mask&mask)==0u){continue;}who=k&0x7fffffffu;o=(p.back*vec4f(o0,1)).xyz;d=(p.back*vec4f(d0,0)).xyz;i=safe(d);base=top;at=p.root;break;}
let n=(k>>28u)&7u;let f=k&0xfffffffu;for(var j=f;j<=f+n;j++){let q=&tris[j];let e1=q.b;let e2=q.c;let s=cross(d,e2);let det=dot(e1,s);let r=o-q.a;let u=dot(r,s);let w=cross(r,e1);let v=dot(d,w);let t=dot(e2,w)/det;let g=abs(det);let sg=sign(det);
if(u*sg>=0.&&v*sg>=0.&&(u+v)*sg<=g&&t>0.&&t<h.t){h=Hit(t,u/det,v/det,q.id,who);if(any){return h;}}}}}
return h;}
fn trace(o:vec3f,d:vec3f,far:f32,mask:u32)->Hit{return walk(o,d,far,false,mask);}
fn blocked(o:vec3f,d:vec3f,far:f32,mask:u32)->bool{return walk(o,d,far,true,mask).tri!=${EMPTY}u;}`;
  /* several meshes in one list of points and triangles, one after another: parts is { name: [first index, how many, …] } */
  function forest({ points, index, parts }) {
    const N = [], T = [], at = {}; let node = 0, tri = 0; for (const k in parts) { const m = mesh(points, index, parts[k], node, tri), n = m.tris.length / 12; at[k] = { root: node, box: m.box }; N.push(m.nodes); T.push(m.tris); node += m.nodes.length / NODE; tri += n; }
    const nodes = new Float32Array(node * NODE), tris = new Float32Array(tri * 12); let o = 0; for (const x of N) { new Uint32Array(nodes.buffer).set(new Uint32Array(x.buffer), o); o += x.length; } o = 0; for (const x of T) { new Uint32Array(tris.buffer).set(new Uint32Array(x.buffer), o); o += x.length; } return { nodes, tris, at };
  }
  if (typeof window === 'undefined') { onmessage = e => { const r = forest(e.data); postMessage(r, [r.nodes.buffer, r.tris.buffer]); }; return; }
  /* the same file works beside the page, so that the page never waits for it */
  const HERE = document.currentScript && document.currentScript.src, grow = data => new Promise((ok, no) => { const w = new Worker(HERE); w.onmessage = e => { ok(e.data); w.terminate(); }; w.onerror = e => { w.terminate(); no(Error('rays: ' + e.message)); }; w.postMessage(data); });
  window.Rays = { mesh, forest, grow, pieces, back, TYPES, WALK, NODE, EMPTY, LEAF };
})();
