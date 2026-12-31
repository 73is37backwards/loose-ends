/* What happens to a picture after its light is known, the same for every experience: noise that is calmed, points that are gathered from picture to picture until they are as fine as the screen,
   the lens, the glow, the film, and lines drawn over it in the points of the screen itself.
   The scene hands over, at the size at which it was drawn: gloss (light of the mirrors, and how far it came from), sunlight, depth together with how each point has moved, and a guide: how each point lies, how rough it is and how far. */
(function () {
  'use strict';
  const { WGSL } = window.Light, MAIN = '@compute @workgroup_size(8,8) fn main(@builtin(global_invocation_id) g:vec3u){let q=vec2i(g.xy);';
  /* what every step may ask: sizes, how the points were moved, and the lens */
  const FIELDS = { size: 'vec2f', full: 'vec2f', jit: 'vec2f', shift: 'vec2f', nth: 'f32', fresh: 'f32', restless: 'f32', focus: 'f32', power: 'f32', most: 'f32', glow: 'f32', crisp: 'f32', expo: 'f32', vig: 'f32', part: 'f32', seed: 'f32', mid: 'vec2f', screen: 'vec2f' };

  /* ---- noise. First in time: each point follows what it was, and what the mirrors show follows the thing seen in them. Then in space: neighbours that lie on the same surface lend each other what they saw ---- */
  const TIME = `${MAIN}let hi=vec2i(k.size)-1;let e0=textureLoad(depth,q,0);let z=e0.r;let G=textureLoad(guide,q,0);let r=G.z;var c=textureLoad(gloss,q,0);var s0=textureLoad(sun,q,0).r;if(z>200.){textureStore(o,q,c);textureStore(p_,q,vec4f(1,0,0,0));return;}
/* a scene may ask only some of the points in each picture: the others (sun below nought) take what their neighbours on the same surface have found */
let asked=s0>=0.;var m=vec3f(0);var mm=vec3f(0);var sm=0.;var n9=0.;var near_=vec4f(0);var ns=0.;var nw=0.;for(var y=-1;y<2;y++){for(var x=-1;x<2;x++){let p=clamp(q+vec2i(x,y),vec2i(0),hi);let t=textureLoad(sun,p,0).r;if(t<0.){continue;}let g_=textureLoad(gloss,p,0);let v=fold(g_.rgb);m+=v;mm+=v*v;sm+=t;n9+=1.;if(!asked){let H=textureLoad(guide,p,0);let w=exp(-abs(H.w-z)/(z*.004)-dot(H.xy-G.xy,H.xy-G.xy)*900.)+1e-4;near_+=vec4f(v,g_.a)*w;ns+=t*w;nw+=w;}}}m/=max(n9,1.);sm/=max(n9,1.);let sd=sqrt(max(mm/max(n9,1.)-m*m,vec3f(0)));var own=fold(c.rgb);if(!asked){own=near_.rgb/max(nw,1e-5);c.a=near_.a/max(nw,1e-5);s0=ns/max(nw,1e-5);}
let uv=(vec2f(q)+.5)/k.size;let v=e0.yz;let u=uv-v;var n=0.;var old=own;var sold=s0;
if(k.fresh<.5&&all(u>vec2f(0))&&all(u<vec2f(1))){let zo=textureLoad(depthWas,vec2i(u*k.size),0).r;if(abs(zo-z)<.02*z+.02){let e=textureSampleLevel(was,smp,u,0.);let t=textureSampleLevel(sunWas,smp,u,0.);n=t.g*64.;let wide=mix(1.1,2.6,smoothstep(.05,.35,r));old=clamp(e.rgb,m-sd*wide-.004,m+sd*wide+.004);n*=1.-.85*smoothstep(.02,.35,length(e.rgb-old)/(lum(m)+.03));let far_=length(v*k.size);n=min(n,mix(64.,20.,smoothstep(.2,3.,far_)));sold=t.r;}}
/* what is almost a mirror is not remembered here, for each picture sees it from a point a little moved: gathering makes it fine later */let had=n;n=min(n+1.,mix(select(3.,1.,asked),select(24.,64.,k.restless<.5),smoothstep(.04,.26,r)));if(had<1.){n=1.;}
textureStore(o,q,vec4f(mix(old,own,1./n),c.a));textureStore(p_,q,vec4f(mix(sold,s0,max(1./(had+1.),.05)),n/64.,sm,0));}`;
  const SPACE = `${MAIN}let hi=vec2i(k.size)-1;let G=textureLoad(guide,q,0);let c0=textureLoad(src,q,0);let s0=textureLoad(sun,q,0);if(G.w>200.){textureStore(o,q,c0);textureStore(p_,q,s0);return;}
/* a mirror is left alone; the rougher and the farther what it shows, the wider; and less when much has been gathered already */
let r=G.z;let n=s0.g*64.;let wide=clamp(r*r*30.*mix(1.,.35,smoothstep(4.,40.,n))*clamp(c0.a*2.,.25,1.),0.,1.);let half_=smoothstep(0.,.06,s0.b)*smoothstep(1.,.94,s0.b);
var c=c0.rgb;var w=1.;var s=s0.r;var ws=1.;if(wide>.04||half_>.01){for(var i=0;i<9;i++){if(i==4){continue;}let x=vec2i(i%3,i/3)-1;let p=q+x*STEP;if(any(p<vec2i(0))||any(p>hi)){continue;}let H=textureLoad(guide,p,0);let same=exp(-abs(H.w-G.w)/(G.w*.004*f32(STEP)+.0005)-dot(H.xy-G.xy,H.xy-G.xy)*160.-f32(x.x*x.x+x.y*x.y)*.35);if(same<.01){continue;}
let a=same*wide*exp(-abs(H.z-r)*30.);if(a>.01){c+=textureLoad(src,p,0).rgb*a;w+=a;}let b=same*half_;if(b>.01){s+=textureLoad(sun,p,0).r*b;ws+=b;}}}
textureStore(o,q,vec4f(c/w,c0.a));textureStore(p_,q,vec4f(s/ws,s0.gb,0));}`;

  /* ---- gathering. The picture was drawn small, each time with its points moved a little: every point of the screen remembers what it has seen, follows it, and forgets it when it no longer agrees with what is there ---- */
  const ROUND = `${MAIN}let hi=vec2i(k.size)-1;var m=vec3f(0);var mm=vec3f(0);var zn=1e4;var zx=0.;var at=vec2i(0);for(var y=-1;y<2;y++){for(var x=-1;x<2;x++){let s=textureLoad(cur,clamp(q+vec2i(x,y),vec2i(0),hi),0);m+=s.rgb;mm+=s.rgb*s.rgb;if(s.a<zn){zn=s.a;at=vec2i(x,y);}zx=max(zx,s.a);}}m/=9.;let v=textureLoad(depth,clamp(q+at,vec2i(0),hi),0).yz;textureStore(a,q,vec4f(m,zn));textureStore(b,q,vec4f(sqrt(max(mm/9.-m*m,vec3f(0)))*1.35+.0015,zx));textureStore(c,q,vec4f(v,0,0));}`;
  const GATHER = `
fn past(u:vec2f)->vec4f{let p=u*k.full;let c=floor(p-.5)+.5;let f=p-c;let w0=f*(-.5+f*(1.-.5*f));let w1=1.+f*f*(-2.5+1.5*f);let w2=f*(.5+f*(2.-1.5*f));let w3=f*f*(-.5+.5*f);let w=w1+w2;let a=(c-1.)/k.full;let b=(c+w2/w)/k.full;let d=(c+2.)/k.full;
let s=textureSampleLevel(old,smp,vec2f(b.x,a.y),0.)*(w.x*w0.y)+textureSampleLevel(old,smp,vec2f(a.x,b.y),0.)*(w0.x*w.y)+textureSampleLevel(old,smp,b,0.)*(w.x*w.y)+textureSampleLevel(old,smp,vec2f(d.x,b.y),0.)*(w3.x*w.y)+textureSampleLevel(old,smp,vec2f(b.x,d.y),0.)*(w.x*w3.y);return s/(w.x*w0.y+w0.x*w.y+w.x*w.y+w3.x*w.y+w.x*w3.y);}
${MAIN}if(any(vec2f(q)>=k.full)){return;}let uv=(vec2f(q)+.5)/k.full;let p=uv*k.size+k.jit;let i0=clamp(vec2i(floor(p)),vec2i(0),vec2i(k.size)-1);let s0=textureLoad(cur,i0,0);let cl=textureSampleLevel(cur,smp,p/k.size,0.);let zn=textureLoad(mean,i0,0).a;let zx=textureLoad(wide,i0,0).a;let m=textureSampleLevel(mean,smp,p/k.size,0.).rgb;let r=textureSampleLevel(wide,smp,p/k.size,0.).rgb;
let v=textureLoad(go,i0,0).xy;let u=uv-v;if(k.fresh>.5||any(u<vec2f(0))||any(u>vec2f(1))){textureStore(o,q,cl);return;}
let t=max(past(u),vec4f(0));let moved=length(v*k.full);/* something stood here that has gone, or has come: what is remembered is of another thing */let gone=t.a<zn*.97-.02||t.a>zx*1.03+.02;let near_=clamp(t.rgb,m-r,m+r);
/* a point that stands still is made of the few that fell right on it; one that moves, or has just changed, of all those around it, or its edge would be a saw */
let new_=clamp(max(select(0.,1.,gone),length(t.rgb-near_)/(length(r)+.004)),0.,1.);let calm=(1.-smoothstep(.3,3.,moved))*(1.-new_);let d0=(fract(p)-.5)*k.full/k.size;let e=exp(-1.1*dot(d0,d0));
let c=mix(cl,s0,e*calm);let h=vec4f(near_,clamp(t.a,zn,zx));textureStore(o,q,mix(h,c,mix(select(.13+.30*new_,.75,gone),mix(.012,.105,e),calm)));}`;

  /* ---- the lens. What is not at the distance looked at spreads into a disc, at half the size; how far travels in the last channel ---- */
  const COC = 'fn coc(z:f32)->f32{return clamp((1./k.focus-1./max(z,.1))*k.power,-k.most,k.most);}';
  const HALF = `${MAIN}let n=vec2f(textureDimensions(o));if(any(vec2f(q)>=n)){return;}let uv=(vec2f(q)+.5)/n;let px=.5/n;var c=vec3f(0);var w=0.;var z=1e4;for(var i=0;i<4;i++){let s=textureSampleLevel(src,smp,uv+(vec2f(f32(i&1),f32(i>>1))*2.-1.)*px*.5,0.);let v=unfold(s.rgb);let e=1./(1.+max(v.r,max(v.g,v.b))*.12);c+=v*e;w+=e;z=min(z,s.a);}textureStore(o,q,vec4f(c/w,z));}`;
  const BOKEH = `${COC}
${MAIN}let n=vec2f(textureDimensions(o));if(any(vec2f(q)>=n)){return;}let uv=(vec2f(q)+.5)/n;let px=1./n;let c0=textureSampleLevel(src,smp,uv,0.);let k0=coc(c0.a);var c=min(c0.rgb,vec3f(30.));var w=1.;var m=abs(k0);var r=.9;for(var a=T*ign(vec2f(q));r<k.most;a+=2.39996){let s=textureSampleLevel(src,smp,uv+vec2f(cos(a),sin(a))*r*px,0.);let kk=abs(coc(s.a));let g_=smoothstep(r-.7,r+.7,select(kk,min(kk,abs(k0)*2.),s.a>c0.a));c+=mix(c/w,min(s.rgb,vec3f(30.)),g_);m=max(m,kk*g_);w+=1.;r+=1.5/r;}textureStore(o,q,vec4f(c/w,m));}`;
  /* ---- the glow: smaller and smaller, and back ---- */
  const DOWN = `${MAIN}let n=vec2f(textureDimensions(o));if(any(vec2f(q)>=n)){return;}let uv=(vec2f(q)+.5)/n;let px=1./vec2f(textureDimensions(src));var c=textureSampleLevel(src,smp,uv,0.).rgb*.25;if(FIRST){c=vec3f(0);}for(var i=0;i<4;i++){let d=vec2f(f32(i&1),f32(i>>1))*2.-1.;var v=textureSampleLevel(src,smp,uv+d*px*select(1.,1.5,FIRST),0.).rgb;if(FIRST){v=unfold(v);let l=max(v.r,max(v.g,v.b));v=min(v,vec3f(14.))/(1.+l*.04)*.25;c+=v;}else{c+=v*.1875;}}textureStore(o,q,vec4f(c,1));}`;
  const UP = `${MAIN}let n=vec2f(textureDimensions(o));if(any(vec2f(q)>=n)){return;}let uv=(vec2f(q)+.5)/n;let px=1./vec2f(textureDimensions(src));var c=vec3f(0);for(var x=-1;x<2;x++){for(var y=-1;y<2;y++){c+=textureSampleLevel(src,smp,uv+vec2f(f32(x),f32(y))*px*1.1,0.).rgb*f32((2-abs(x))*(2-abs(y)));}}textureStore(o,q,vec4f(c*(.86/16.)+textureLoad(own,q,0).rgb*.5,1));}`;
  /* ---- the film: a curve drawn once on a strip, and the darkening towards the corners ---- */
  const FILM = `fn strip(x:f32)->f32{return textureSampleLevel(film,smp,vec2f(sqrt(x*.0625)*(1023./1024.)+.5/1024.,.5),0.).r;}
fn develop(c0:vec3f,u:vec2f)->vec3f{let q=(u-k.mid)*vec2f(k.screen.x/k.screen.y,1.)*k.part;var c=c0*mix(1.,smoothstep(1.35,.25,length(q)),k.vig);c=clamp(c*k.expo-.0022,vec3f(0),vec3f(16));let t=max(max(c.r,max(c.g,c.b)),1e-4);c=.5*(vec3f(strip(c.r),strip(c.g),strip(c.b))+c*(strip(t)/t));return select(1.055*pow(max(c,vec3f(1e-6)),vec3f(1./2.4))-.055,c*12.92,c<vec3f(.0031308));}`;
  const FULL = '@vertex fn vs(@builtin(vertex_index) i:u32)->@builtin(position) vec4f{return vec4f(select(-1.,3.,i==1u),select(-1.,3.,i==2u),0,1);}';
  const LAST = `${FULL}${FILM}
@fragment fn fs(@builtin(position) at:vec4f)->@location(0) vec4f{let uv=at.xy/k.screen;let px=1./k.full;let e=textureSampleLevel(sharp,smp,uv,0.).rgb;let a=textureSampleLevel(sharp,smp,uv+vec2f(px.x,0),0.).rgb;let b=textureSampleLevel(sharp,smp,uv-vec2f(px.x,0),0.).rgb;let c=textureSampleLevel(sharp,smp,uv+vec2f(0,px.y),0.).rgb;let d=textureSampleLevel(sharp,smp,uv-vec2f(0,px.y),0.).rgb;let lo=min(e,min(min(a,b),min(c,d)));let hi=max(e,max(max(a,b),max(c,d)));let w=sqrt(clamp(min(lo,1.-hi)/max(hi,vec3f(1e-3)),vec3f(0),vec3f(1)))*k.crisp;var s=unfold(clamp((e-(a+b+c+d)*w)/(1.-4.*w),vec3f(0),vec3f(.985)));
if(k.most>1.1){let p=1./vec2f(textureDimensions(blurred));let v=(textureSampleLevel(blurred,smp,uv+p*vec2f(.75,.25),0.)+textureSampleLevel(blurred,smp,uv+p*vec2f(-.25,.75),0.)+textureSampleLevel(blurred,smp,uv+p*vec2f(-.75,-.25),0.)+textureSampleLevel(blurred,smp,uv+p*vec2f(.25,-.75),0.))*.25;s=mix(s,v.rgb,smoothstep(.45,1.5,v.a));}
let f=develop(s+textureSampleLevel(bloom,smp,uv,0.).rgb*k.glow,uv);let n=ign(at.xy+k.seed)-.5;return vec4f(f+n*(1.5/255.+.004*(1.-f.g)*f.g),1);}`;
  /* ---- lines: each stretch is a capsule, joined without seams because the brightest wins ---- */
  const LINE = `struct L_{a:vec4f,b:vec4f,c:vec4f,d:vec4f}
struct V_{@builtin(position) at:vec4f,@location(0) q:vec2f,@location(1)@interpolate(flat) l:vec2f,@location(2) e:vec2f,@location(3)@interpolate(flat) c:vec4f,@location(4)@interpolate(flat) h:vec2f}
@vertex fn vs(@builtin(vertex_index) i:u32,@builtin(instance_index) n:u32)->V_{let s=lines[n];var o:V_;let A=j.view*vec4f(s.a.xyz,1);let B=j.view*vec4f(s.b.xyz,1);if(min(A.w,B.w)<.1||s.c.a<=0.){o.at=vec4f(2,2,2,1);return o;}let p=A.xy/A.w*j.res*.5;let r=B.xy/B.w*j.res*.5;var e=r-p;let L=length(e);e=select(vec2f(1,0),e/max(L,1e-6),L>1e-3);let m=vec2f(-e.y,e.x);let H=max(s.d.x*j.res.y*s.d.w/(A.w+B.w),s.d.y*j.dpr)*.5;let g=H+1.5;let u=vec2f(select(L+g,-g,(i&1u)==0u),select(g,-g,i<2u));let z=p+e*u.x+m*u.y;let f=clamp(u.x/max(L,1e-3),0.,1.);
o.q=u;o.l=vec2f(L,H);o.e=vec2f(mix(A.w,B.w,f),mix(s.a.w,s.b.w,f));o.c=s.c;o.h=vec2f(s.d.z,H);o.at=vec4f(z/j.res*2.,0,1);return o;}
@fragment fn dark(v:V_)->@location(0) vec4f{if(v.q.x<0.||v.q.x>=v.l.x){discard;}return vec4f(0,0,0,1.-pow(1.-min(v.c.a*smoothstep(v.l.y+1.,v.l.y*.25,abs(v.q.y)),1.),.62));}
@fragment fn fs(v:V_)->@location(0) vec4f{let L=v.l.x;let H=v.l.y;let x=clamp(v.q.x,0.,L);let d=length(v.q-vec2f(x,0));var a=clamp(H+.5-d,0.,1.);if(H<.75){a*=.35+.65*H/.75;}let uv=v.at.xy/j.res;let z=textureLoad(scene,vec2i(uv*vec2f(textureDimensions(scene))),0).a;let hid=select(smoothstep(.012,.045,v.e.x-z),0.,v.h.x>1.5);a*=1.-hid*select(1.,.86,v.h.x>.5);let t=select(1.,.78+.22*sin(v.e.y*260.+v.q.y/H*2.6),H>3.);let c=v.c.rgb*v.c.a*a*t*(1.-.45*smoothstep(0.,1.,d/H));return vec4f(select(develop(c,uv),c,j.plain>.5),0);}`;

  async function make(G, format, film) {
    const k = G.block(FIELDS), J = { view: 'mat4x4f', res: 'vec2f', dpr: 'f32', plain: 'f32' }, j = [G.block(J), G.block(J)], smp = G.smooth, O = 'out rgba16float', B_ = 'out rg11b10ufloat', C = (name, uses, code, more = '') => G.pass({ name, uses: { k, ...uses }, code: h => h + WGSL + more + code }); void B_;
    const line = (fs, blend, fmt) => G.pass({ name: 'lines', uses: { k, j: j[0], smp: 'smp', film: 'tex', scene: 'raw', lines: 'read array<L_>' }, draw: { fs, topology: 'triangle-strip', targets: [{ format: fmt, blend: { color: blend, alpha: { srcFactor: 'one', dstFactor: 'one', operation: 'add' } } }] }, code: h => h + WGSL + FILM + LINE }), MAX = { srcFactor: 'one', dstFactor: 'one', operation: 'max' };
    const NOISE = { guide: 'raw', sun: 'raw', o: O, p_: O }, P = {}; await Promise.all(Object.entries({
      time: () => C('calm in time', { ...NOISE, depth: 'raw', gloss: 'raw', depthWas: 'raw', was: 'tex', sunWas: 'tex', smp: 'smp' }, TIME), space1: () => C('calm in space', { ...NOISE, src: 'raw' }, SPACE, 'const STEP=1;'), space2: () => C('calm in space', { ...NOISE, src: 'raw' }, SPACE, 'const STEP=2;'),
      round: () => C('gather', { cur: 'raw', depth: 'raw', a: O, b: O, c: O }, ROUND), gather: () => C('gather', { cur: 'tex', mean: 'tex', wide: 'tex', go: 'raw', old: 'tex', smp: 'smp', o: O }, GATHER),
      half: () => C('lens', { src: 'tex', smp: 'smp', o: O }, HALF), bokeh: () => C('lens', { src: 'tex', smp: 'smp', o: O }, BOKEH), down1: () => C('glow', { src: 'tex', smp: 'smp', o: O }, DOWN, 'const FIRST=true;'), down: () => C('glow', { src: 'tex', smp: 'smp', o: O }, DOWN, 'const FIRST=false;'), up: () => C('glow', { src: 'tex', own: 'raw', smp: 'smp', o: O }, UP),
      last: () => G.pass({ name: 'film', uses: { k, sharp: 'tex', blurred: 'tex', bloom: 'tex', film: 'tex', smp: 'smp' }, draw: { targets: [{ format }] }, code: h => h + WGSL + LAST }),
      line: () => line('fs', MAX, format), glowing: () => line('fs', MAX, 'rgba16float'), dark: () => line('dark', { srcFactor: 'zero', dstFactor: 'one-minus-src-alpha', operation: 'add' }, format) }).map(async ([n, f]) => { P[n] = await f(); }));
    const strip = G.texture(film.length, 1, 'rgba16float', { use: Core.X.TEXTURE_BINDING | Core.X.STORAGE_BINDING }), fb = G.buffer(film), put = await G.pass({ name: 'strip', uses: { f: 'read array<f32>', o: O }, code: '@compute @workgroup_size(64) fn main(@builtin(global_invocation_id) g:vec3u){if(g.x<arrayLength(&f)){textureStore(o,vec2i(i32(g.x),0),vec4f(f[g.x]));}}' }); G.begin(); G.run(put, { f: fb, o: strip }, film.length); G.end();
    let S = null; const all = () => [...S.gloss, ...S.sun, ...S.tmp, S.mean, S.wide, S.go, ...S.gone, S.halfA, S.halfB, ...S.chain, ...S.back];
    /* w, h: what it is drawn at; W, H: the points of the window; fw, fh: what is remembered; own: the pixels of the page */
    function sheets(w, h, W, H, fw, fh, own) {
      if (S) { for (const x of all()) x.t.destroy(); G.forget(...Object.values(P)); } const two = (a, b, f) => [G.sheet(a, b, f), G.sheet(a, b, f)], hk = Math.min(.5, own / W || .5), hw = Math.round(W * hk), hh = Math.round(H * hk), chain = [], back = []; let a = W >> 2, b = H >> 2; while (a > own * .6) { a >>= 1; b >>= 1; } for (let i = 0; i < 6 && Math.min(a, b) > 6; i++) { chain.push(G.sheet(a, b)); back.push(G.sheet(a, b)); a >>= 1; b >>= 1; }
      S = { w, h, W, H, fw, fh, own, gloss: two(w, h), sun: two(w, h), tmp: two(w, h), mean: G.sheet(w, h), wide: G.sheet(w, h), go: G.sheet(w, h), gone: two(fw, fh), halfA: G.sheet(hw, hh), halfB: G.sheet(hw, hh), chain, back, nth: 0, fresh: 1 }; k.set({ size: [w, h], full: [fw, fh], screen: [W, H] }); return S;
    }
    /* noisy light in, calm light out: { gloss, sun } */
    function calm({ gloss, sun, depth, depthWas, guide }) {
      const i = S.nth & 1, w = S.w, h = S.h, A = S.gloss[i], a = S.gloss[1 - i], C_ = S.sun[i], c = S.sun[1 - i], [t0, t1] = S.tmp;
      G.run(P.time, { k, depth, guide, sun, gloss, depthWas, was: a, sunWas: c, smp, o: t0, p_: t1 }, w, h); G.run(P.space1, { k, guide, src: t0, sun: t1, o: A, p_: C_ }, w, h); G.run(P.space2, { k, guide, src: A, sun: C_, o: t0, p_: t1 }, w, h); return { gloss: t0, sun: t1 };
    }
    function gather(cur, depth) { const now = S.gone[S.nth & 1], then = S.gone[1 - (S.nth & 1)]; G.run(P.round, { k, cur, depth, a: S.mean, b: S.wide, c: S.go }, S.w, S.h); G.run(P.gather, { k, cur, mean: S.mean, wide: S.wide, go: S.go, old: then, smp, o: now }, S.fw, S.fh); S.now = now; return now; }
    function lens() { if (S.most <= 1.1) return; G.run(P.half, { k, src: S.now, smp, o: S.halfA }, S.halfA.w, S.halfA.h); G.run(P.bokeh, { k, src: S.halfA, smp, o: S.halfB }, S.halfB.w, S.halfB.h); }
    /* lines: { data, n } with sixteen numbers for each stretch */
    const lb = G.buffer(9000 * 64), eb = G.buffer(1500 * 64);
    function finish(view, line, edge, dpr, target, again) {
      if (line.n) G.write(lb, line.data, 0, line.n * 16); if (edge.n) G.write(eb, edge.data, 0, edge.n * 16); j[0].set({ view, res: [S.W, S.H], dpr, plain: 0 }).push(); const R = (q, b) => ({ k, j: q, smp, film: strip, scene: S.now, lines: b }), { chain: C, back: B } = S;
      if (!again) { C.forEach((c, i) => { G.run(i ? P.down : P.down1, { k, src: i ? C[i - 1] : S.now, smp, o: c }, c.w, c.h); if (!i && line.n) { j[1].set({ view, res: [c.w, c.h], dpr: c.h * dpr / S.H, plain: 1 }).push(); G.draw('glow', { color: [{ v: c.v, keep: true }] }, d => d.use(P.glowing, R(j[1], lb)).draw(4, line.n)); } }); for (let i = C.length - 1; i > 0; i--) G.run(P.up, { k, src: i === C.length - 1 ? C[i] : B[i], own: C[i - 1], smp, o: B[i - 1] }, B[i - 1].w, B[i - 1].h); }
      G.draw('film', { color: [{ v: target }] }, d => { d.use(P.last, { k, sharp: S.now, blurred: S.halfB, bloom: B[0], film: strip, smp }).draw(3); if (edge.n) d.use(P.dark, R(j[0], eb)).draw(4, edge.n); if (line.n) d.use(P.line, R(j[0], lb)).draw(4, line.n); });
    }
    return { k, sheets, calm, gather, lens, finish, get S() { return S; } };
  }
  window.Lens = { make };
})();
