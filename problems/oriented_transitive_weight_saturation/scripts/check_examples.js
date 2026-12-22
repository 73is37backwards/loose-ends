// Independent literal semantic smoke checks. Run with Node.js, no packages.
// Checks the padded transitive upper witness at n=2E for seven weight vectors,
// including stars/matching, rejects deletion mutants, validates two small
// cyclic exceptional cores, and checks all <3-arc hosts on six vertices for
// the two-edge matching. Both directions of each missing edge are tested.
// Usage: node check_examples.js. Expected output: one JSON line with seven cost records, where
// n=2E, ending in "matchingN6UnderThreeChecked":451. A failed check throws.
// NOT an exhaustive lower-bound check for general weights or a replacement for Lean.
function assert(h,msg) { if(!h)throw Error(msg); }
function* subsets(xs,k,at=0,buf=[]){
 if(k===0){yield buf.slice();return;}
 for(let i=at;i+k<=xs.length;i++){
  buf.push(xs[i]);yield* subsets(xs,k-1,i+1,buf);buf.pop();
 }
}
function containsPlus(A,w){
 const n=A.length, v=Array.from({length:n},(_,i)=>i);
 const active=v.filter(x=>v.some(y=>A[x][y]||A[y][x]));
 if(active.length<w.reduce((s,x)=>s+x,2))return false;
 function walk(i,taken,rest){
  if(i===w.length)return rest.some(x=>rest.some(y=>A[x][y]));
  for(const S of subsets(rest,w[i])){
   if(S.some(y=>taken.some(x=>!A[x][y])))continue;
   if(walk(i+1,taken.concat(S),rest.filter(x=>!S.includes(x))))return true;
  }
  return false;
 }
 return walk(0,[],active);
}
function sat(A,w){
 if(containsPlus(A,w))return false;
 for(let a=0;a<A.length;a++)for(let b=0;b<A.length;b++)if(a!==b&&!A[a][b]&&!A[b][a]){
  A[a][b]=true;
  const ok=containsPlus(A,w);
  A[a][b]=false;
  if(!ok)return false;
 }
 return true;
}
function make(n,arc){return Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>arc(i,j)))}
const costs=[];
for(const w of [[1,1],[1,2],[2,1],[2,2],[1,3,1],[1,2,2],[1,1,1,1,1]]){
 let r=w.reduce((x,y)=>x+y), E=r*(r+1)/2, n=2*E;
 const A=make(n,(a,b)=>a<b&&b<=r);
 assert(sat(A,w),"upper witness literal");
 A[0][1]=false;
 assert(!sat(A,w),"delete-one-arc mutant accepted");
 costs.push({w,r,n,E});
}
for(const t of [2,3]){
 const n=3*t+2;
 const A=make(n,(a,b)=>a<3*t&&b<3*t&&((Math.floor(b/t)-Math.floor(a/t)+3)%3===1));
 assert(sat(A,[t,t]),"exception literal");
 assert(A.flat().filter(Boolean).length===3*t*t,"exception count");
}
const n=6,pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
let c=0;
for(let e=0;e<3;e++)for(const E of subsets(pairs,e))for(let mask=0;mask<1<<e;mask++){
 const A=make(n,()=>false);
 for(let j=0;j<e;j++){
  const [a,b]=E[j];
  if(mask>>j&1)A[b][a]=true;else A[a][b]=true;
 }
 assert(!sat(A,[1,1]),"matching lower witness violated");
 c++;
}
console.log(JSON.stringify({costs,cycleWeights:[2,3],matchingN6UnderThreeChecked:c}));
