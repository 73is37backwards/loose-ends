/* The core on which the experiences are drawn, over WebGPU. It knows nothing about any of them. What it gives:
   - block(fields): the numbers that a shader reads, written by name from here;
   - pass({ uses, code, … }): a program that says by name what it reads and writes. The declarations, the layouts and the groups come from that list, so nothing is numbered by hand;
   - a frame made of passes, each with its time on the card (G.clock) when somebody wants to know where it goes.
   Everything slow happens before the first picture: the programs are built side by side and without stopping the page, and a group is made once for each set of things it binds. */
(function () {
  'use strict';
  const B = window.GPUBufferUsage, X = window.GPUTextureUsage, S = window.GPUShaderStage; if (!B) return;
  const KIND = { f32: [4, 4, 1], u32: [4, 4, 1], vec2f: [8, 8, 2], vec3f: [16, 12, 3], vec4f: [16, 16, 4], vec4u: [16, 16, 4], mat4x4f: [16, 64, 16] };
  const LOOK = { tex: ['texture_2d<f32>', { sampleType: 'float' }], raw: ['texture_2d<f32>', { sampleType: 'unfilterable-float' }], uint: ['texture_2d<u32>', { sampleType: 'uint' }], cube: ['texture_cube<f32>', { sampleType: 'float', viewDimension: 'cube' }], cubes: ['texture_cube_array<f32>', { sampleType: 'float', viewDimension: 'cube-array' }], layers: ['texture_2d_array<f32>', { sampleType: 'float', viewDimension: '2d-array' }] };

  async function open({ features = [], limits = {} } = {}) {
    const adapter = await navigator.gpu.requestAdapter({ powerPreference: 'high-performance' }); if (!adapter || adapter.info && adapter.info.isFallbackAdapter) return null;
    for (const k in limits) if (adapter.limits[k] < limits[k]) return null;
    const d = await adapter.requestDevice({ requiredFeatures: ['timestamp-query', ...features].filter(f => adapter.features.has(f)), requiredLimits: limits }), G = { d, times: {}, ready: false, faults: [] };
    d.addEventListener('uncapturederror', e => { if (G.faults.length < 20) { G.faults.push(e.error.message); console.error(e.error.message); } }); G.lost = d.lost;

    /* ---- what is kept on the card ---- */
    G.buffer = (x, more = 0) => { const n = typeof x === 'number' ? x : x.byteLength, b = d.createBuffer({ size: Math.max(16, n + 3 & ~3), usage: B.STORAGE | B.COPY_DST | more }); if (typeof x !== 'number') d.queue.writeBuffer(b, 0, x.buffer || x, x.byteOffset || 0, n); return b; };
    G.write = (b, x, at = 0, n = x.length) => d.queue.writeBuffer(b, at, x, 0, n);
    G.texture = (w, h, format, { mips = 1, layers = 1, cube = false, use = X.TEXTURE_BINDING | X.STORAGE_BINDING } = {}) => { const t = d.createTexture({ size: [w, h, layers], format, mipLevelCount: mips, usage: use }); return { t, w, h, format, mips, v: t.createView(cube ? { dimension: 'cube-array' } : {}), level: (l, layer) => t.createView({ dimension: layer === undefined && layers > 1 ? '2d-array' : '2d', baseMipLevel: l, mipLevelCount: 1, ...(layer === undefined ? {} : { baseArrayLayer: layer, arrayLayerCount: 1 }) }) }; };
    G.sheet = (w, h, format = 'rgba16float') => G.texture(w, h, format, { use: X.TEXTURE_BINDING | X.STORAGE_BINDING | X.RENDER_ATTACHMENT | X.COPY_SRC });
    G.target = (w, h, format) => G.texture(w, h, format, { use: X.TEXTURE_BINDING | X.RENDER_ATTACHMENT });
    G.sampler = (o = {}) => d.createSampler({ magFilter: 'linear', minFilter: 'linear', mipmapFilter: 'linear', ...o });
    G.smooth = G.sampler(); G.tiled = G.sampler({ addressModeU: 'repeat', addressModeV: 'repeat', maxAnisotropy: 8 }); G.slant = G.sampler({ maxAnisotropy: 8 });
    /* a picture with all its smaller copies */
    G.image = (src, mips = true) => { const w = src.width, h = src.height, n = mips ? 1 + Math.floor(Math.log2(Math.max(w, h))) : 1, t = G.texture(w, h, 'rgba8unorm', { mips: n, use: X.TEXTURE_BINDING | X.STORAGE_BINDING | X.COPY_DST | X.RENDER_ATTACHMENT }); d.queue.copyExternalImageToTexture({ source: src }, { texture: t.t }, [w, h]); if (n > 1) { G.begin(); for (let l = 1; l < n; l++) G.run(half, { src: t.level(l - 1), o: t.level(l) }, Math.max(1, w >> l), Math.max(1, h >> l)); G.end(); } return t; };

    /* ---- numbers by name. A field is a type, or a type and how many: 'vec4f*14' ---- */
    G.block = fields => {
      let at = 0, body = ''; const F = {}; for (const k in fields) { const [t, n] = fields[k].split('*'); if (n && KIND[t][1] % 16) throw Error(k + ': browsers do not agree on how a list of ' + t + ' lies; use vec4f'); const [al, sz, c] = KIND[t], step = n ? Math.ceil(sz / 16) * 16 : sz; at = Math.ceil(at / al) * al; F[k] = { at: at / 4, c, step: step / 4, n: +n || 0, u: t.endsWith('u') || t === 'u32' }; at += n ? step * n : sz; body += `${k}:${n ? `array<${t},${n}>` : t},`; }
      const size = Math.ceil(at / 16) * 16, f = new Float32Array(size / 4), u = new Uint32Array(f.buffer), b = d.createBuffer({ size, usage: B.UNIFORM | B.COPY_DST });
      return { block: true, body, b, f, set(v) { for (const k in v) { const q = F[k], x = v[k]; if (!q) throw Error('no field ' + k); const to = q.u ? u : f; if (typeof x === 'number') to[q.at] = x; else for (let i = 0; i < x.length; i++) to[q.at + i] = x[i]; } return this; }, push() { d.queue.writeBuffer(b, 0, f); return this; } };
    };

    /* ---- a program. uses: { name: block | 'tex' | 'raw' | 'cubes' | … | 'smp' | 'read T' | 'write T' | 'out format' | 'outs format' }; draw: what a program that draws needs besides ---- */
    G.pass = async ({ name, uses, code, draw, constants }) => {
      const see = draw ? S.FRAGMENT | S.VERTEX : S.COMPUTE, entries = []; let head = '', i = 0;
      for (const k in uses) { const u = uses[k], e = { binding: i, visibility: see }; if (u.block) { e.buffer = { type: 'uniform' }; head += `struct ${k}_{${u.body}}\n@group(0)@binding(${i})var<uniform> ${k}:${k}_;\n`; } else { const [a, b] = [u.split(' ')[0], u.slice(u.indexOf(' ') + 1)]; let t; if (LOOK[a]) { [t, e.texture] = LOOK[a]; } else if (a === 'smp') { t = 'sampler'; e.sampler = { type: 'filtering' }; } else if (a === 'out') { t = `texture_storage_2d<${b},write>`; e.storageTexture = { format: b, access: 'write-only' }; e.visibility = draw ? S.FRAGMENT : see; } else if (a === 'outs') { t = `texture_storage_2d_array<${b},write>`; e.storageTexture = { format: b, access: 'write-only', viewDimension: '2d-array' }; } else if (a === 'read') { t = b; e.buffer = { type: 'read-only-storage' }; } else if (a === 'write') { t = b; e.buffer = { type: 'storage' }; e.visibility = draw ? S.FRAGMENT : see; } else throw Error('what is ' + u); head += `@group(0)@binding(${i})var${a === 'read' ? '<storage,read>' : a === 'write' ? '<storage,read_write>' : ''} ${k}:${t};\n`; } entries.push(e); i++; }
      const text = 'diagnostic(off,derivative_uniformity);\n' + (typeof code === 'function' ? code(head) : head + code), module = d.createShaderModule({ code: text, label: name }), info = await module.getCompilationInfo(), bad = info.messages.filter(m => m.type === 'error'); if (bad.length) throw Error(name + '\n' + bad.slice(0, 5).map(m => `${m.message}  «${text.split('\n')[m.lineNum - 1]?.slice(Math.max(0, m.linePos - 60), m.linePos + 60)}»`).join('\n'));
      const bind = d.createBindGroupLayout({ entries }), layout = d.createPipelineLayout({ bindGroupLayouts: [bind] }), p = draw ? await d.createRenderPipelineAsync({ label: name, layout, vertex: { module, entryPoint: draw.vs || 'vs', buffers: draw.buffers || [], constants }, fragment: draw.targets ? { module, entryPoint: draw.fs || 'fs', targets: draw.targets, constants } : undefined, primitive: { topology: draw.topology || 'triangle-list', cullMode: 'none' }, depthStencil: draw.depth }) : await d.createComputePipelineAsync({ label: name, layout, compute: { module, entryPoint: 'main', constants } });
      return { name, p, bind, names: Object.keys(uses), kept: [] };
    };
    const group = (P, R) => {
      const L = P.names, K = P.kept; find: for (const e of K) { for (let i = 0; i < L.length; i++) if (e.w[i] !== R[L[i]]) continue find; return e.g; }
      const w = L.map(k => { if (!R[k]) throw Error(P.name + ' lacks ' + k); return R[k]; }), g = d.createBindGroup({ layout: P.bind, entries: w.map((r, binding) => ({ binding, resource: r.block ? { buffer: r.b } : r instanceof GPUBuffer ? { buffer: r } : r.v || r })) }); K.unshift({ w, g }); if (K.length > 12) K.pop(); return g;
    };
    G.forget = (...P) => { for (const p of P) p.kept.length = 0; };

    /* ---- a frame ---- */
    let enc = null, run = null; const MOST = 64; let clock = null, names = [];
    G.clock = on => { if (!on || !d.features.has('timestamp-query')) { clock = null; return; } clock = { q: d.createQuerySet({ type: 'timestamp', count: MOST * 2 }), b: d.createBuffer({ size: MOST * 16, usage: B.QUERY_RESOLVE | B.COPY_SRC }), free: Array.from({ length: 4 }, () => d.createBuffer({ size: MOST * 16, usage: B.MAP_READ | B.COPY_DST })) }; G.times = {}; };
    const stamp = name => { if (!clock || names.length >= MOST) return {}; const i = names.push(name) - 1; return { timestampWrites: { querySet: clock.q, beginningOfPassWriteIndex: i * 2, endOfPassWriteIndex: i * 2 + 1 } }; }, stop = () => { if (run) { run.end(); run = null; } };
    G.begin = () => { enc = d.createCommandEncoder(); names = []; };
    /* so many points, in groups of eight by eight or of sixty-four in a row */
    G.run = (P, R, w, h = 0, z = 1) => { if (!run || clock) { stop(); run = enc.beginComputePass({ ...stamp(P.name) }); } run.setPipeline(P.p); run.setBindGroup(0, group(P, R)); if (h) run.dispatchWorkgroups(Math.ceil(w / 8), Math.ceil(h / 8), z); else run.dispatchWorkgroups(Math.ceil(w / 64)); };
    G.go = (P, R, x, y = 1) => { if (!run || clock) { stop(); run = enc.beginComputePass({ ...stamp(P.name) }); } run.setPipeline(P.p); run.setBindGroup(0, group(P, R)); run.dispatchWorkgroups(x, y); };
    G.draw = (name, { color, depth }, fn) => { stop(); const r = enc.beginRenderPass({ ...stamp(name), colorAttachments: color.map(c => ({ view: c.v || c.view || c, loadOp: c.keep ? 'load' : 'clear', storeOp: 'store', clearValue: c.clear || [0, 0, 0, 0] })), depthStencilAttachment: depth }); fn({ use(P, R) { r.setPipeline(P.p); r.setBindGroup(0, group(P, R)); return r; }, r }); r.end(); };
    /* A browser goes on asking for sixty pictures a second while the card falls behind: they wait in a line, longer and longer, and the hand sees what it did a third of a second ago. So nobody asks for a picture while two are on their way: free() says whether one may be drawn, and counts those that came too late. How long a picture took says nothing, for a card with little to do slows its clock down */
    let pending = 0, last = 0; const pace = G.pace = { asked: 0, late: 0, fine: 0, wait: 300, up: false, get pending() { return pending; } };
    G.free = () => { const now = performance.now(), ok = pending < 2; pace.asked++; if (ok) last = now; else if (now - last > 14) { pace.late++; pace.fine = 0; } pace.fine++; return ok; };
    /* the share of the points that may be drawn: less when pictures come late, more again when none has for a while; and each time that more was too much it waits longer before it tries again */
    G.ease = (k, least = .6) => {
      if (pace.asked < 40) return k; const late = pace.late / pace.asked; pace.asked = pace.late = 0;
      if (late > .12 && k > least) { if (pace.up) pace.wait = Math.min(7200, pace.wait * 3); pace.up = false; pace.asked = -20; return Math.max(least, k * (late > .35 ? .72 : .85)); }
      if (k < 1 && pace.fine > pace.wait) { pace.up = true; pace.fine = 0; pace.asked = -20; return Math.min(1, k * 1.18); } return k;
    };
    G.end = whole => {
      stop(); const m = clock && names.length && clock.free.pop(), list = names; if (m) { enc.resolveQuerySet(clock.q, 0, list.length * 2, clock.b, 0); enc.copyBufferToBuffer(clock.b, 0, m, 0, list.length * 16); } d.queue.submit([enc.finish()]); enc = null; if (whole) { pending++; const off = () => { pending--; }; d.queue.onSubmittedWorkDone().then(off, off); }
      if (m) { const c = clock; m.mapAsync(1).then(() => { const x = new BigUint64Array(m.getMappedRange()), t = {}; let all = [Infinity, 0]; list.forEach((k, i) => { const a = Number(x[i * 2]), b = Number(x[i * 2 + 1]); t[k] = (t[k] || 0) + (b - a) / 1e6; all = [Math.min(all[0], a), Math.max(all[1], b)]; }); t.all = (all[1] - all[0]) / 1e6; for (const k in t) G.times[k] = G.times[k] === undefined ? t[k] : G.times[k] * .9 + t[k] * .1; m.unmap(); c.free.push(m); }, () => { }); }
    };
    const half = await G.pass({ name: 'half', uses: { src: 'tex', o: 'out rgba8unorm' }, code: `@compute @workgroup_size(8,8) fn main(@builtin(global_invocation_id) g:vec3u){let q=vec2i(g.xy);let m=vec2i(textureDimensions(src))-1;var c=vec4f(0);for(var i=0;i<4;i++){c+=textureLoad(src,min(q*2+vec2i(i&1,i>>1),m),0);}textureStore(o,q,c*.25);}` }); return G;
  }
  window.Core = { open, B, X };
})();
