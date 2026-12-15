// Standalone JS, no imports. Bit j labels site j. All masks ordered by increasing integer.
"use strict";
function ok(x,msg="check failed"){if(!x)throw Error(msg)}
const range=n=>Array.from({length:n},(_,i)=>i), pop=m=>{let i=0;for(;m;m&=m-1)i++;return i};
const subs=(x,k)=>{let a=[];for(let s=x;s;s=(s-1)&x) if(pop(s)===k) a.push(s);return a.reverse()};
const LS=[
"012334564045632110255614650231234062340565612610431023456125042163053643402514351026",
"521012365404654332104320365601615243614620453250161045236043154062132652514305230146"];
const A=0b111000001100, B=0b000111110000, M=3, I=12, J=48, K=A^I, full=A|B|M;
ok(full===4095&&K===3584);
const isC=e=>pop(e&A)>3||(pop(e&A)===3&&(e&M)===M);
const cells=subs(full,6), union=new Map(), slots=[K|J|1,K|J|2], predicted=[];
const adj=(a,b)=>pop(a^b)===2;
const pm=(mask,allowed)=>{
 if(!mask)return [[]];
 let u=mask&-mask;
 return subs(mask^u,1).flatMap(v=>allowed(u|v)?pm(mask^u^v,allowed).map(l=>[u|v,...l]):[]);
};
const labels=e=>subs(e,1).map(j=>Math.log2(j)).join(',');
for(let d=0;d<2;d++){
 const T=subs(511,3), coloring=new Map(T.map((e,i)=>[e,+LS[d][i]]));
 ok(LS[d].length===84&&[...coloring.values()].every(c=>Number.isInteger(c)&&c>=0&&c<=6));
 for(let edge of subs(511,2))ok(new Set(T.filter(e=>(e&edge)===edge).map(e=>coloring.get(e))).size===7);
 const lift=e=>d?((K|63)^((e&63)|((e&448)<<3))):(K|e);
 const reserved=d?J:I, W=511^reserved^M;
 const known=T.filter(e=>isC(lift(e)));
 ok(known.length===54&&known.every(e=>(e&reserved)||(e&M)===M));
 for(let e of known){
   const f=lift(e);ok(!union.has(f)||union.get(f)===coloring.get(e));union.set(f,coloring.get(e));
 }
 const free=(edge,c)=>!known.some(e=>(e&edge)===edge&&coloring.get(e)===c);
 let assignment=new Map();
 for(let c=0;c<7;c++){
   let menus=[1,2].map(z=>{
     const h=subs(W,1).filter(u=>free(z|u,c)).reduce((x,y)=>x|y,0);
     return pm(h,e=>free(e,c));
   });
   let pairs=menus[0].flatMap(a=>menus[1].filter(b=>b.every(x=>!a.includes(x))).map(b=>[a,b]));
   ok(pairs.length===1,"not forced");
   for(let z=0;z<2;z++)for(let uv of pairs[0][z]){
     let e=(1<<z)|uv;
     ok(coloring.get(e)===c&&!assignment.has(lift(e)));
     assignment.set(lift(e),c);
   }
 }
 ok(assignment.size===20);
 for(let e of assignment.keys())ok(cells.filter(h=>isC(h)&&adj(e,h)).every(h=>known.some(t=>lift(t)===h)),"incomplete C neighborhood");
 predicted.push(assignment);
}
ok(union.size===90);
for(let [u,a] of union)for(let [v,b] of union)if(adj(u,v))ok(a!==b);
const shared=[...predicted[0].keys()].filter(e=>predicted[1].has(e));
ok(shared.length===2&&shared.every(e=>slots.includes(e)));
for(let slot of slots){
 let freeColors=range(7).filter(c=>![...union].some(([e,a])=>a===c&&adj(e,slot)));
 let pair=predicted.map(m=>m.get(slot));
 ok(freeColors.join("")==="01");
 ok(pair.join("")===(slot===slots[0]?"10":"01"));
 console.log("Slot",labels(slot),"C allows",freeColors,"forced by primal and dual",pair);
}
console.log("PASS: proper union of 90 known cells; each link individually completable, but their F2 projections are disjoint.");
