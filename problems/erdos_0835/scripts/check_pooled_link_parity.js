// Erdős 835, pooled link obstructions. Plain JavaScript; no dependencies.
"use strict";
function ok(x,msg="check failed"){if(!x)throw Error(msg)}
const range=n=>Array.from({length:n},(_,i)=>i), pairs=V=>V.flatMap((v,i)=>V.slice(i+1).map(w=>[v,w])), edge=(v,w)=>v<w?""+v+w:""+w+v;
const choose=(arr,m)=>!m?[[]]:arr.flatMap((v,i)=>choose(arr.slice(i+1),m-1).map(t=>[v,...t]));
function pm(V,L){
  if(!V.length)return [[]];
  let [v,...T]=V;
  return T.flatMap(w=>L.includes(edge(v,w))?pm(T.filter(u=>u!==w),L).map(M=>[edge(v,w),...M]):[]);
}
function pairMenus(A,B){return A.flatMap(M=>B.filter(N=>!N.some(e=>M.includes(e))).map(N=>[M,N]))}
function checkSupport(V,domains,exact=false){
  let slots=[0,1].flatMap(z=>pairs(V).map(e=>[z,edge(...e)]));
  for(let D of domains)ok(D.length);
  for(let [z,e] of slots){
    let load=domains.reduce((s,D)=>s+D.filter(P=>P[z].includes(e)).length/D.length,0);
    if(exact)ok(load===1);
  }
  return slots.map(([z,e])=>domains.flatMap((D,c)=>D.every(P=>P[z].includes(e))?[c]:[]))
}
function parity(domains,mask){
  let result=mask.length%2;
  for(let D of domains){
    let a=new Set(D.map(P=>mask.filter(([z,e])=>P[z].includes(e)).length%2));
    if(a.size>1)return "variable";
    result^=[...a][0];
  }
  return result?"obstruction":"consistent";
}
// Eliminate coordinate slots on a rooted star in each graph copy.
// Requires correct summed vertex degrees and fixed vertex sets per color.
function oddWitness(V,D) {
  let slots=[0,1].flatMap(z=>pairs(V.slice(1)).map(e=>[z,edge(...e)]));
  for(let z of [0,1])for(let v of V){
    let d=L=>L[z].filter(e=>e.includes(String(v))).length;
    ok(D.every(H=>H.every(P=>d(P)===d(H[0]))));
    ok(D.reduce((s,H)=>s+d(H[0]),0)===V.length-1)
  }
  let bit=i=>1n<<BigInt(i);
  let encode=P=>slots.reduce((a,[z,e],i)=>P[z].includes(e)?a|bit(i):a,0n);
  let rows=[],rhs=bit(slots.length)-1n;
  for(let L of D){
    let a=encode(L[0]);rhs^=a;
    for(let P of L.slice(1)){
      let r=encode(P)^a;
      for(let j=0;j<slots.length;j++)if(r&bit(j)){
        if(rows[j])r^=rows[j];else{rows[j]=r;break}
      }
    }
  }
  // Recover a separating covector by carrying a unit vector through
  // the transpose of the elimination acting on the right-hand side.
  for(let j=0;j<slots.length;j++)if(rows[j]&&(rhs&bit(j)))rhs^=rows[j];
  if(!rhs)return null;
  let m=rhs&(-rhs),dot=(x,y)=>{let b=x&y,h=0;while(b){h^=1;b&=b-1n}return h};
  for(let j=slots.length-1;j>=0;j--)if(rows[j]&&dot(m,rows[j]))m^=bit(j);
  let mask=slots.filter((_,i)=>m&bit(i));ok(parity(D,mask)==="obstruction");return mask;
}
function control6(F,G,f,positive) {
  // 0,1 markers; 2..6 unmarked; 7,8 the two deleted A sites.
  const Q=range(7),V=Q.slice(2),K=range(9),C=new Map(),key=T=>T.slice().sort().join("");
  const put=(T,c)=>{ok(c>=0&&c<=6&&!C.has(key(T)));C.set(key(T),c)};
  for(let v of Q)put([7,8,v],v);
  for(let [i,e] of pairs(Q).entries()){put([7,...e],+F[i]);put([8,...e],+G[i])}
  for(let v of V)put([0,1,v],+f[v-2]);
  function checkC(){
    for(let [a,b] of pairs(K)){
      let vals=K.filter(v=>v!==a&&v!==b).map(v=>C.get(key([a,b,v]))).filter(c=>c!==undefined);
      ok(vals.length===new Set(vals).size);
      if(a>=7||b>=7||(a===0&&b===1)||C.size===84)ok(vals.length===7);
    }
  }
  ok(C.size===54);checkC();
  const free=(e,c)=>!K.some(v=>!e.includes(v)&&C.get(key([...e,v]))===c);
  const D=Q.map(c=>pairMenus(...[0,1].map(z=>pm(V.filter(v=>free([z,v],c)),pairs(V).filter(e=>free(e,c)).map(e=>edge(...e))))));
  ok(D.every(L=>L.length===1));
  let forced=checkSupport(V,D,positive);ok(Boolean(oddWitness(V,D))===!positive);
  if(!positive){
    let X=forced.slice(0,10),Y=forced.slice(10);ok(Y.every(T=>T.length===1));
    ok(X[1].join("")==="02"); // 24
    let U=[2,4],delta=pairs(V).filter(([a,b])=>U.includes(a)!==U.includes(b)).map(e=>edge(...e));
    let crossing=D.reduce((s,L)=>s+L[0][0].filter(e=>delta.includes(e)).length,0);
    ok(crossing===4&&delta.length===6);
    ok(parity(D,[[0,"24"]])==="obstruction");
    console.log("k=6 negative:",{forcedX24:X[1],crossing,target:delta.length});
  }else{
    for(let c of Q)for(let z of [0,1])for(let e of D[c][0][z])put([z,...e.split("").map(Number)],c);
    // Lex triples on 2..6. Verify all C(9,3) cells independently.
    for(let [i,T] of choose(V,3).entries())put(T,+"1506423645"[i]);
    ok(C.size===84);checkC();
    console.log("k=6 positive: all 84 triples, all 36 pairs.");
  }
}
control6("214365056346543012210","451632605234301265104","36150",false);
control6("214365056346543012210","351624605424301265103","46150",true);

function abstract10(){
  // Abstract domains, NOT asserted to arise from a global C.
  let U=range(5),V=range(7),q=range(11),cycle=U.map(i=>edge(i,(i+1)%5));
  let D=U.map(c=>{
    let W=U.filter(i=>i!==c),L=pairs(W).filter(([a,b])=>(a+b-2*c)%5!==0).map(e=>edge(...e));
    let A=pm(W,L);return pairMenus(A,A);
  });
  for(let i of U){
    let j=(i+1)%5;
    D.push([[[edge(i,5),edge(j,6)],i===0?["56"]:[edge(j,5),edge(i,6)]]]);
  }
  D.push([[["56"],["15","06"]]]);
  const f=[0,1,5,10,4,2,3],used=new Set(f);
  ok(used.size===7);
  for(let z of [0,1]){
    let count=0;
    for(let c of q){
      let support=E=>E.join("").split("").map(Number).sort(),W=support(D[c][0][z]);
      ok(D[c].every(P=>support(P[z]).join("")===W.join("")&&!P[0].some(e=>P[1].includes(e))));
      ok(W.length===new Set(W).size&&!W.includes(f.indexOf(c)));
      let r=W.length/2-1-(used.has(c)?0:1);ok(Number.isInteger(r)&&r>=0);count+=r;
    }
    ok(count===6);
  }
  let forced=checkSupport(V,D,true);ok(oddWitness(V,D));
  ok(forced.filter(vals=>!vals.length).length===20);
  ok(U.every(c=>D[c].length===2));
  for(let v of V){
    let incident=E=>E.filter(e=>e.includes(String(v)));
    let choices=D.map(L=>L.map(P=>P.map(incident)));
    function local(c,A,B){if(c===11)return A.length===6&&B.length===6;
      return choices[c].some(([X,Y])=>!X.some(e=>A.includes(e))&&!Y.some(e=>B.includes(e))&&local(c+1,A.concat(X),B.concat(Y)))}
    ok(local(0,[],[]));
  }
  ok(parity(D,cycle.map(e=>[0,e]))==="obstruction");
  console.log("abstract k=10: uniform fractional cover and seven joint vertex checks pass; mod-2 pentagon fails.");
}
abstract10();
