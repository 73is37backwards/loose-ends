// Erdős 835: adjacent-center controls. Ordinary JS, no external dependencies.
"use strict";
function check(b, msg="failed check") { if (!b) throw Error(msg); }
const seq=n=>Array.from({length:n},(_,i)=>i);
const masks=a=>a.reduce((m,x)=>m|1<<x,0);
const bits=x=>{let b=[];for(;x;x&=x-1)b.push(x&-x);return b;};
const pop=x=>bits(x).length;
const sub=(x,j)=>{let b=[];for(let s=x;;s=(s-1)&x){if(j===undefined||pop(s)===j)b.push(s);if(!s)return b;}};
const sum=(l,f)=>l.reduce((s,x)=>s+f(x),0);
const pairs=a=>a.flatMap((x,i)=>a.slice(i+1).map(y=>[x,y]));
const perms=a=>a.length?a.flatMap(x=>perms(a.filter(y=>y!==x)).map(l=>[x,...l])):[[]];
const match=a=>a.length?a.slice(1).flatMap(x=>match(a.slice(1).filter(y=>y!==x)).map(m=>[[a[0],x],...m])):[[]];
const disj=(a,b)=>a.every(m=>!b.includes(m));
function noncross(a){
  if(!a.length)return [[]];
  let out=[];
  for(let i=1;i<a.length;i+=2)
    for(let b of noncross(a.slice(1,i)))for(let c of noncross(a.slice(i+1)))
       out.push([[a[0],a[i]],...b,...c]);
  return out;
}
function balanced(t) {
  const k=2*t, all=(1<<(2*k))-1, A=(1<<(k-1))-1, x=1<<(k-1), y=x<<1, B=all^A^x^y;
  let R=sub(all,k).filter(L=>pop(L&A)>t||pop(L&A)===t&&!!(L&(x|y)));
  let C=R.filter(L=>pop(L&A)>t||(L&(x|y))===(x|y));
  let tests=0, stars=sub(all,k-1);
  for (let pm of noncross(seq(2*k))) {
    // Every star sum is zero for this signed product on transversals.
    let g=new Int32Array(1<<(2*k)), f=new Int32Array(1<<(2*k)), u=new Int32Array(1<<(2*k));
    for(let j=0;j<(1<<k);j++)g[masks(pm.map((e,i)=>e[j>>i&1]))]=(-1)**pop(j);
    for(let L of R)f[L]=g[L];
    for(let T of sub(A,t)){
      let P=(A^T)|x|y;
      for(let J of sub(B,t-1))u[J]=-sum(bits(P),p=>f[T|J|p]);
      for(let J of sub(B,t)){
        f[T|J]=sum(sub(B^J),S=>{
          let d=sum(sub(B,t-1),K=>(K&S)===S?u[K]:0);
          check(d%(t-pop(S))===0,"nonintegral odd-tail step");
          return (-1)**pop(S)*d/(t-pop(S));
        });
        check(f[T|J]===g[T|J],"recovery");
      }
    }
    for(let L of sub(all,k))if(pop(A&L)<t)f[L]=f[all^L];
    for(let D of stars){
      let z=sum(bits(all^D),v=>f[D|v]);
      check(z===0,pop(A&D)===t-1?"middle cross-star":"other star");
    }
    tests++;
  }
  return {k,C:C.length,R:R.length,tests};
}
function two() {
  let label={3:0,5:1,9:2,12:0,10:1,6:2};
  for(let v of [1,2,4,8])check(new Set(bits(15^v).map(w=>label[v|w])).size===3);
}
function four() {
  // 0,1 are center colors and 2,3,4 index the three peripheral rows and columns.
  let a=[2,3,4], parityFree=0, orientable=0;
  for(let pi of perms(a)) {
    if(pi.some((j,i)=>j===a[i]))continue;
    let P=(i,j)=>a.filter(c=>c!==i&&c!==j).concat(i===j?[]:[pi[i-2]===j?0:1]);
    for(let i of a)for(let c of seq(5)) {
      let target=c<2?1:c===i?0:2;
      check(sum(a,j=>+P(i,j).includes(c))===target);
      check(sum(a,j=>+P(j,i).includes(c))===target);
    }
    parityFree++;
    // A checkerboard of each peripheral color forces the two off-diagonals equal in orientation.
    if(pairs(a).every(([i,j])=>P(i,j).join()===P(j,i).join()))orientable++;
  }
  check(parityFree===2&&orientable===0);return {parityFree,orientable};
}
function six() {
  const V=seq(7), W=seq(5), H=pairs(W), mm=l=>l.map(masks);
  const fac=(ms,r=5)=>r?ms.flatMap((m,i)=>fac(ms.slice(i+1).filter(n=>disj(m,n)),r-1).map(l=>[m,...l])):[[]];
  const ms=c=>match(V.filter(x=>x!==c)).map(mm), fs=c=>fac(ms(c)).flatMap(l=>perms(l));
  // Bit 0 and bit 1 are x,y. Local demands use only the two factor matchings m,n.
  function force(m,n){
    const av=e=>!m.includes(e)&&!n.includes(e);
    let xy=av(3)?V.slice(2).filter(v=>av((1<<v)|1)&&av((1<<v)|2)):[null], hit=[];
    for(let b of xy){
      let P=[1,2].map(z=>match(V.slice(2).filter(v=>v!==b&&av((1<<v)|z))).map(mm).filter(a=>a.every(av)));
      for(let u of P[0])for(let v of P[1])if(disj(u,v))
        hit.push((b===null?[]:[3|1<<b]).concat(u.map(e=>e|1),v.map(e=>e|2)));
    }
    check(hit.length===1,"not uniquely forced");return hit[0];
  }
  let local=[];
  for(let c of [0,1,2]){
    let l=pairs(ms(c)).filter(([m,n])=>disj(m,n));check(l.length===60);
    for(let [m,n] of l)force(m,n);
    local.push(l.length);
  }
  const expand=f=>[...f,...H.map(([i,j])=>force(f[i],f[j]))];
  let F=fs(0);check(F.length===720);
  let root=expand(F[0]), A=fs(1).map(expand), B=fs(2).map(expand);
  // Permutations fixing 0,1,2 still send the first unordered factorization to all six.
  let orbit=new Set(perms([3,4,5,6]).map(l=>[0,1,2,...l]).map(sig=>
    root.slice(0,5).map(m=>m.map(e=>masks(V.filter(v=>1<<v&e).map(v=>sig[v]))).sort().join('-')).sort().join(';')));
  check(orbit.size===6);
  const ok=(a,b,mask)=>a.every((m,i)=>disj(i>=5?m.filter(t=>(t&mask)===mask):m,b[i]));
  let stats=[];
  for(let mask of [127,3,1,0]){
    let a=A.filter(v=>ok(root,v,mask)),b=B.filter(v=>ok(root,v,mask));
    stats.push([mask,a.length,b.length,sum(a,x=>b.filter(y=>ok(x,y,mask)).length)]);
  }
  check(JSON.stringify(stats)===JSON.stringify([[127,124,124,2088],[3,24,60,64],[1,24,24,0],[0,24,24,0]]));
  return {local,orbit:orbit.size,stats};
}
two();
console.log(JSON.stringify({balanced:[1,2,3].map(balanced),four:four(),six:six()}));
