// Independent audit of finite prefix state: JS (Node or standard V8).
// Usage: node odd-audit.js. Expected output: one JSON record per case (m,d); every reachable set is complete and every macro order equals d.
// The script throws, with a nonzero exit status, if any check fails.
const cases=[[3,27],[3,81],[3,243],[5,125],[5,625],[6,81],[10,125],[15,2025],[21,9261],[30,3375]];
function calc(m,d,limit=20000){
 const M=m*d, g=(a,b)=>b?g(b,a%b):a, gcd=g(m,d);
 let K=1,E=1,tmp=BigInt(m)**3n;while(tmp%BigInt(d)){K++;tmp*=BigInt(m);}
 tmp=BigInt(gcd);while(tmp%BigInt(d)){E++;tmp*=BigInt(gcd);}
 let L=(K+1)*E;
 let mod=(a,n=d)=>((a%n)+n)%n;
 let poly=(len=K+1)=>Array(len).fill(0);
 function add(a,b,len=K+1){return Array.from({length:len},(_,i)=>mod((a[i]||0)+(b[i]||0)))}
 function scale(a,s,len=K+1){return Array.from({length:len},(_,i)=>mod((a[i]||0)*mod(s)))}
 function mul(a,b,len=K+1){let c=poly(len);for(let i=0;i<a.length;i++)for(let j=0;j<b.length&&i+j<len;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);return c;}
 function onepow(n,len=K+1){let a=poly(len);a[0]=1;for(let i=0;i<n;i++)a=mul(a,[1,1],len);return a}
 let Y=onepow(m,K+2);Y[0]=0;
 let A=poly();for(let r=0;r<m;r++)A=add(A,scale(onepow(m-1-r),r+1));
 function T(P){let yk=poly(K+2),Q=poly(K+2);yk[0]=1;for(let i=0;i<=K;i++){Q=add(Q,scale(yk,P[i],K+2),K+2);yk=mul(yk,Y,K+2);}
 return add(scale(Q.slice(1),m),mul(Q,A));}
 function step(st,r){let [B,P]=st,Z=mul(onepow(r),T(P));for(let a=0;a<r;a++)Z=add(Z,scale(onepow(r-1-a),m*P[0]+(a+1)*B));return [mod(m*P[0]+(r+1)*B,M),Z];}
 // Direct recurrence for B and exact prefix polynomial recurrence.
 let B=new Uint32Array(limit+1);B[0]=1;let P=Array(limit+1);P[0]=poly();for(let t=1;t<=limit;t++){B[t]=mod(B[t-1]+B[Math.floor(t/m)],M);P[t]=add(mul([1,1],P[t-1]),[mod(B[t-1])]);}
 let bad=0, checks=0;for(let t=0;t<=Math.floor((limit-m+1)/m);t++)for(let r=0;r<m;r++){let n=m*t+r,Z=step([B[t],P[t]],r);if(Z[0]!==B[n]||Z[1].some((x,i)=>x!==P[n][i]))bad++;checks++;}
 // Independent direct partition enumeration by unbounded-knapsack DP.
 let b=new Uint32Array(Math.min(limit*m,200000)+1);b[0]=1;for(let p=1;p<b.length;p*=m)for(let n=p;n<b.length;n++)b[n]=mod(b[n]+b[n-p],M);
 let dpbad=0;for(let n=0;n<b.length;n++)if(b[n]!==B[Math.floor(n/m)])dpbad++;
 // Basis of all retained prefix coordinates and effective-digit reset.
 let resetbad=0;
 for(let k=0;k<=K;k++){let P0=poly();P0[k]=1;for(let i=0;i<L;i++)P0=T(P0);if(P0.some(x=>x))resetbad++;}
 let F=[];for(let j=1;j<=m;j++){let st=step([1,poly()],j-1);for(let i=0;i<L;i++)st=step(st,0);if(st[1].some(x=>x))resetbad++;F.push(st[0]);}
 let seen=new Uint8Array(M),Q=[1];seen[1]=1;for(let i=0;i<Q.length;i++)for(let f of F){let b=mod(Q[i]*f,M);if(!seen[b]){seen[b]=1;Q.push(b);}}
 let order=1, G=mod(F[m-2]*F[m-2],M),v=G;while(v!==1&&order<=d){v=mod(v*G,M);order++;}
 return {m,d,K,E,L,transition_checks:checks,transition_bad:bad,direct_DP:b.length,direct_bad:dpbad,reset_basis:K+1,reset_bad:resetbad,reachable_Q:Q.length,expected:M,G_order:order,expected_order:d};
}
const results=cases.map(([m,d])=>calc(m,d));
console.log(JSON.stringify(results,null,2));
const failed=results.filter(c=>c.transition_bad||c.direct_bad||c.reset_bad||c.reachable_Q!==c.expected||c.G_order!==c.expected_order);
if(failed.length)throw Error('audit failed for '+failed.map(c=>c.m+','+c.d).join('; '));

