// Finite checks for the one-doubled-class theorem: tournament families, the census of parent
// tournaments of orders 5 to 7, twelve saturated hosts and rejected mutants. Not a proof.
// Usage: node check_carousel_census.js (no packages, about one second).
// Expected output: one JSON line with 69 family parameters, 7 carousels, "necessary" counts
// 24, 0 and 720 for orders 5, 6 and 7, and mutants {"reversed":84,"deleted":84,"inside":14}.
// A failed check throws.

function assert(b,msg){if(!b)throw Error(msg);}
function range(n){return Array.from({length:n},(_,i)=>i);}
function pop(x){let n=0;for(;x;x&=x-1)n++;return n;}
function* bits(x){for(;x;x&=x-1)yield 31-Math.clz32(x&-x);}
function* subsets(mask,k){if(k===0){yield 0;return;}while(mask){const b=mask&-mask;mask^=b;if(pop(mask)<k-1)break;for(const tail of subsets(mask,k-1))yield b|tail;}}
function arcT(n,i,j){const d=(n+j-i)%n;return d>0&&d<=((n-1)>>1);}
function arcU(n,i,j){const k=(n-1)>>1;return i>k&&j>k?i>j:arcT(n,i,j);}
function arcW(n,i,j){const k=n-1;return i===j?false:i===k?j%2===0:j===k?i%2===1:i<j;}
const special={familyParameters:0,carousels:0};
for(let k=2;k<=70;k++){
 let n=2*k+1;
 let sink=(f,d)=>range(n).some(v=>v!==d&&range(n).every(w=>w===d||!f(n,v,w)));
 assert(sink(arcU,0)&&!sink(arcU,k+1),"U");
 assert(sink(arcW,2*k)&&!sink(arcW,2*k-2),"W");
 let r=range(n).filter(i=>i&&i!==k+1);
 for(let i=0;i<r.length;i++)for(let j=0;j<r.length;j++)assert(arcT(n,r[i],r[j])===arcT(n-2,i,j),"contract");
 for(let i=1;i<n;i++)if(i!==k&&i!==k+1)assert(arcT(n,k,i)===arcT(n,k+1,i),"twin");
 special.familyParameters++;
}
for(let n=5;n<=17;n+=2){
 let A=range(n).map(i=>range(n).reduce((m,j)=>m|(arcT(n,i,j)?1<<j:0),0)),full=(1<<n)-1;
 for(let m=1;m<full;m++)if(pop(m)>1)assert([...bits(full^m)].some(j=>{let s=A[j]&m;return s&&s!==m;}),"T prime");
 special.carousels++;
}
function census(n){
 let N=1<<n,full=N-1,A=new Uint32Array(n),pairs=range(n).flatMap(i=>range(n).slice(i+1).map(j=>[i,j]));
 for(let i=0;i<n;i++)A[i]=(full^(2**(i+1)-1));
 const hist=(d)=>{let h=0;for(let i=0;i<n;i++)if(i!==d)h+=1<<(3*pop(A[i]&~(1<<d)));return h;};
 function modules(S){let out=[]; for(let m=(S-1)&S;m;m=(m-1)&S)if(pop(m)>1){
   let ok=true;for(let j of bits(S^m)){let a=A[j]&m;if(a&&a!==m){ok=false;break;}}
   if(ok)out.push(m);
 }return out;}
 function isCarousel(){
  if(n%2===0)return false;let nonzero=A[0], in0=(full^1)^nonzero;
  let outs=[...bits(nonzero)].sort((a,b)=>pop(A[b]&nonzero)-pop(A[a]&nonzero));
  let ins=[...bits(in0)].sort((a,b)=>pop(A[b]&in0)-pop(A[a]&in0));
  let ord=[0,...outs,...ins];
  return ord.every((x,i)=>ord.every((y,j)=>Boolean(A[x]&(1<<y))===arcT(n,i,j)));
 }
 let sameScores=0,necessary=0,checked=1<<pairs.length;
 for(let i=0;i<checked;i++){
  if(i){let j=31-Math.clz32(i&-i),[a,b]=pairs[j];A[a]^=1<<b;A[b]^=1<<a;}
  let h=hist(0),d=1;for(;d<n&&hist(d)===h;d++);
  if(d<n)continue;
  sameScores++;
  if(modules(full).length)continue;
  let ok=true; for(d=0;d<n;d++){
    let M=modules(full^(1<<d));
    if(M.length!==1||pop(M[0])!==2){ok=false;break;}
  }
  if(!ok)continue;
  necessary++;assert(isCarousel(),"score cards + strict twin certificate gave noncarousel");
 }
 return {order:n,checked,sameScores,necessary};
}
const parentCensus=[5,6,7].map(census);
function core(p,u,pad){
 let n=p*u+pad,A=range(n).map(i=>range(n).reduce((m,j)=>
    m|((i<p*u&&j<p*u&&arcT(p,Math.floor(i/u),Math.floor(j/u)))?1<<j:0),0));
 return [n,A];
}
function matrices(n,A,Q,u){
 let full=(1<<n)-1, q=Q.length,B=range(n).map(i=>range(n).reduce((m,j)=>m|((A[j]&(1<<i))?1<<j:0),0)),
 all=0;
 for(let i=0;i<n;i++)if(pop(A[i])>=u&&pop(B[i])>=u)all|=1<<i;
 const domain=Array(q).fill(all);
 function copies(i,U,dom){
   if(i===q){
     let E=full^U;return [...bits(E)].some(j=>A[j]&E);
   }
   for(let S of subsets(dom[i]&~U,i===0?2*u:u)){
      let d=dom.slice(),good=true;
      for(let j=i+1;j<q;j++){
        for(let v of bits(S))d[j]&=Q[i][j]?A[v]:B[v];
        d[j]&=~S;
        if(pop(d[j]&~U)<u){good=false;break;}
      }
      if(good&&copies(i+1,U|S,d))return true;
   }
   return false;
 }
 return copies(0,0,domain);
}
function saturation(n,A,Q,u){
 if(matrices(n,A,Q,u))return -1;
 let count=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)
   if(!(A[i]&(1<<j))&&!(A[j]&(1<<i)))for(let [x,y] of [[i,j],[j,i]]){
    A[x]^=1<<y;const ok=matrices(n,A,Q,u);A[x]^=1<<y;
    if(!ok)return -2;
    count++;
   }
 return count;
}
const positives=[];
for(let q of [3,5,7])for(let u of [1,2])for(let pad of [0,2]){
 let Q=range(q).map(i=>range(q).map(j=>arcT(q,i,j))),[n,A]=core(q+2,u,pad);
 let witnessed=saturation(n,A,Q,u),expected=(q+2)*u*(u-1)+2*pad*(n-pad)+pad*(pad-1);
 assert(witnessed===expected,"literal carousel "+[q,u,pad,witnessed,expected]);
 positives.push([q,u,pad,witnessed]);
}
const mutant={reversed:0,deleted:0,inside:0};
{
 let q=5,u=2;const Q=range(q).map(i=>range(q).map(j=>arcT(q,i,j))),[n,A]=core(q+2,u,2);
 for(let i=0;i<n-2;i++){
   for(let j of bits(A[i])){
    A[i]^=1<<j;assert(saturation(n,A,Q,u)<0,"deletion still saturated");mutant.deleted++;
    A[j]^=1<<i;assert(saturation(n,A,Q,u)<0,"reversal still saturated");mutant.reversed++;
    A[j]^=1<<i;A[i]^=1<<j;
   }
   if((i%u)===0)for(let [x,y] of [[i,i+1],[i+1,i]]){
    A[x]^=1<<y;assert(saturation(n,A,Q,u)<0,"intra addition still saturated");mutant.inside++;
    A[x]^=1<<y;
   }
 }
}
const summary={special,parentCensus,positives,mutant};
console.log(JSON.stringify(summary));
