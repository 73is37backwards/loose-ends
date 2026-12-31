/* Light, for every experience on the core: chance that is spread evenly, the way a rough surface sends light back, and rooms (skies) blurred once for every roughness. */
(function () {
  'use strict';
  const WGSL = `
const PI=3.14159265;const T=6.283185307;
/* two numbers that no neighbour has, neither beside nor in the next picture: a dither in space, a golden step in time */
fn ign(p:vec2f)->f32{return fract(52.9829189*fract(dot(p,vec2f(.06711056,.00583715))));}
fn dice(p:vec2f,k:f32)->vec2f{return fract(vec2f(ign(p),ign(p.yx+vec2f(37.,91.)))+k*vec2f(.7548776662,.5698402910));}
fn hash1(n:u32)->u32{var x=n*747796405u+2891336453u;x=((x>>((x>>28u)+4u))^x)*277803737u;return (x>>22u)^x;}
fn unit1(n:u32)->f32{return f32(n>>8u)/16777216.;}
fn oct(n:vec3f)->vec2f{let p=n.xy/(abs(n.x)+abs(n.y)+abs(n.z));return select((1.-abs(p.yx))*select(vec2f(-1),vec2f(1),p>=vec2f(0)),p,n.z>=0.);}
fn unoct(e:vec2f)->vec3f{var n=vec3f(e,1.-abs(e.x)-abs(e.y));let t=max(-n.z,0.);n=vec3f(n.xy+select(vec2f(t),vec2f(-t),n.xy>=vec2f(0)),n.z);return normalize(n);}
fn packn(n:vec3f)->u32{return pack2x16snorm(oct(n));}fn openn(u:u32)->vec3f{return unoct(unpack2x16snorm(u));}
struct Basis{x:vec3f,y:vec3f}
fn basis(n:vec3f)->Basis{let s=select(-1.,1.,n.z>=0.);let a=-1./(s+n.z);let b=n.x*n.y*a;return Basis(vec3f(1.+s*n.x*n.x*a,s*b,-s*n.x),vec3f(b,s+n.y*n.y*a,-n.y));}
/* how much of a mirror there is in a rough thing, seen from so low: F0*x+y */
fn split(NV:f32,r:f32)->vec2f{let a=r*vec4f(-1,-.0275,-.572,.022)+vec4f(1,.0425,1.04,-.04);let b=min(a.x*a.x,exp2(-9.28*NV))*a.x+a.y;return vec2f(-1.04,1.04)*b+a.zw;}
fn schlick(c:f32)->f32{let x=1.-clamp(c,0.,1.);let y=x*x;return y*y*x;}
/* a small mirror of a rough surface, only among those that are seen (Dupuy and Benyoub 2023). The rarest are left out: they would be sparks */
fn facet(V:vec3f,N:vec3f,r:f32,u:vec2f)->vec3f{let a=max(r*r,1e-4);let B=basis(N);let v=vec3f(dot(V,B.x),dot(V,B.y),max(dot(V,N),1e-3));let w=normalize(vec3f(a*v.xy,v.z));let f=T*u.x;let z=(1.-u.y*.88)*(1.+w.z)-w.z;let s=sqrt(clamp(1.-z*z,0.,1.));let h=vec3f(s*cos(f),s*sin(f),z)+w;let m=normalize(vec3f(a*h.xy,max(h.z,0.)));return B.x*m.x+B.y*m.y+N*m.z;}
fn dome(N:vec3f,u:vec2f)->vec3f{let B=basis(N);let r=sqrt(u.x);let f=T*u.y;return B.x*(r*cos(f))+B.y*(r*sin(f))+N*sqrt(max(1.-u.x,0.));}
/* bright light is folded before it is averaged, and opened again after */
fn fold(c:vec3f)->vec3f{return c/(1.+max(c.r,max(c.g,c.b)));}fn unfold(c:vec3f)->vec3f{return c/max(.016,1.-max(c.r,max(c.g,c.b)));}
fn lum(c:vec3f)->f32{return dot(c,vec3f(.2126,.7152,.0722));}
fn cubedir(f:u32,q:vec2f)->vec3f{let u=q*2.-1.;var d=vec3f(-u.x,-u.y,-1);if(f==0u){d=vec3f(1,-u.y,-u.x);}else if(f==1u){d=vec3f(-1,-u.y,u.x);}else if(f==2u){d=vec3f(u.x,1,u.y);}else if(f==3u){d=vec3f(u.x,-1,-u.y);}else if(f==4u){d=vec3f(u.x,-u.y,1);}return normalize(d);}`;

  /* code: fn room(d:vec3f,t:u32)->vec3f, what is seen in a direction. Gives a set of cubes, one for each room, with a level for each roughness (level = 6 * roughness);
     sharp: the same without blurring, with plain smaller copies */
  async function rooms(G, code, count, n) {
    const use = Core.X.TEXTURE_BINDING | Core.X.STORAGE_BINDING, mips = Math.log2(n) - 1, sharp = G.texture(n, n, 'rgba16float', { mips, layers: count * 6, cube: true, use }), rough = G.texture(n >> 1, n >> 1, 'rgba16float', { mips: 7, layers: count * 6, cube: true, use }), num = v => G.block({ n: 'f32', a: 'f32' }).set(v).push(), O = { o: 'outs rgba16float' }, MAIN = '@compute @workgroup_size(8,8) fn main(@builtin(global_invocation_id) g:vec3u){let N=cubedir(g.z%6u,(vec2f(g.xy)+.5)/k.n);let t=g.z/6u;';
    const [paint, small, blur] = await Promise.all([G.pass({ name: 'room', uses: { k: num({}), ...O }, code: h => h + WGSL + code + `${MAIN}var c=vec3f(0);for(var i=0;i<4;i++){c+=room(cubedir(g.z%6u,(vec2f(g.xy)+vec2f(f32(i&1),f32(i>>1))*.5+.25)/k.n),t);}textureStore(o,g.xy,g.z,vec4f(c*.25,1));}` }),
      G.pass({ name: 'room half', uses: { k: num({}), s: 'smp', src: 'cubes', ...O }, code: h => h + WGSL + `${MAIN}textureStore(o,g.xy,g.z,textureSampleLevel(src,s,N,t,0.));}` }),
      G.pass({ name: 'room blur', uses: { k: num({}), s: 'smp', src: 'cubes', ...O }, code: h => h + WGSL + `${MAIN}let B=basis(N);var c=vec3f(0);var w=0.;const K=160;for(var i=0;i<K;i++){let u=(f32(i)+.5)/f32(K);let f=f32(i)*2.3999632;let A=max(k.a*k.a,1e-4);let ct=sqrt((1.-u)/(1.+(A*A-1.)*u));let st=sqrt(1.-ct*ct);let h=B.x*cos(f)*st+B.y*sin(f)*st+N*ct;let l=2.*dot(N,h)*h-N;let nl=dot(N,l);if(nl>0.){let D=A*A/(PI*pow(ct*ct*(A*A-1.)+1.,2.));let lod=.5*log2(max(1./(f32(K)*D*.25+1e-4)/(4.*PI/(6.*${n * n}.)),1.));c+=textureSampleLevel(src,s,l,t,select(lod+.5,0.,k.a<.01)).rgb*nl;w+=nl;}}textureStore(o,g.xy,g.z,vec4f(c/w,1));}` })]);
    const go = (P, R, w) => { G.begin(); G.run(P, R, w, w, count * 6); G.end(); };
    go(paint, { k: num({ n }), o: sharp.level(0) }, n); for (let l = 1; l < mips; l++) go(small, { k: num({ n: n >> l }), s: G.smooth, src: sharp.t.createView({ dimension: 'cube-array', baseMipLevel: l - 1, mipLevelCount: 1 }), o: sharp.level(l) }, n >> l);
    for (let l = 0; l < 7; l++) go(blur, { k: num({ n: n >> 1 + l, a: l / 6 }), s: G.smooth, src: sharp, o: rough.level(l) }, Math.max(1, n >> 1 + l)); return { sharp, rough };
  }
  window.Light = { WGSL, rooms };
})();
