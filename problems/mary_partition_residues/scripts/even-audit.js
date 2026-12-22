// Independent audit of supported moduli at bases divisible by four.
// Usage: node even-audit.js. Expected output: one JSON record per case (m,d); every *_bad count is 0.
// The script throws, with a nonzero exit status, if any check fails.
const cases=[[4,8],[4,32],[4,128],[4,512],[8,32],[8,256],[8,1024],[12,216],[12,1296],[16,128],[16,1024],[20,4000],[24,1728]];
function calc(m,d,limit=12000){
 const M=m*d, gcd=(a,b)=>b?gcd(b,a%b):a, g=gcd(m/2,d);
 let K=1,E=1,tmp=BigInt(m)**3n;while(tmp%BigInt(d)){K++;tmp*=BigInt(m);}
 tmp=BigInt(g);while(tmp%BigInt(d)){E++;tmp*=BigInt(g);}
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
 // Direct block and prefix recurrences.
 let B=new Uint32Array(limit+1);B[0]=1;let P=Array(limit+1);P[0]=poly();for(let t=1;t<=limit;t++){B[t]=mod(B[t-1]+B[Math.floor(t/m)],M);P[t]=add(mul([1,1],P[t-1]),[mod(B[t-1])]);}
 let bad=0, checks=0;for(let t=0;t<=Math.floor((limit-m+1)/m);t++)for(let r=0;r<m;r++){let n=m*t+r,Z=step([B[t],P[t]],r);if(Z[0]!==B[n]||Z[1].some((x,i)=>x!==P[n][i]))bad++;checks++;}
 // Independent partition DP.
 let b=new Uint32Array(Math.min(limit*m,100000)+1);b[0]=1;for(let p=1;p<b.length;p*=m)for(let n=p;n<b.length;n++)b[n]=mod(b[n]+b[n-p],M);
 let dpbad=0;for(let n=0;n<b.length;n++)if(b[n]!==B[Math.floor(n/m)])dpbad++;
 // Reset of all basis vectors, then effective digits and macro.
 let resetbad=0;
 for(let k=0;k<=K;k++){let P0=poly();P0[k]=1;for(let i=0;i<L;i++)P0=T(P0);if(P0.some(x=>x))resetbad++;}
 function reset(st){for(let i=0;i<L;i++)st=step(st,0);if(st[1].some(x=>x))resetbad++;return st}
 let F=[];for(let j=1;j<=m;j++)F.push(reset(step([1,poly()],j-1))[0]);
 let G=reset(step(step([1,poly()],m-2),m-2))[0];
 function primeFactors(n){let out=[];for(let p=2;p*p<=n;p++)while(n%p===0){out.push(p);n/=p;}if(n>1)out.push(n);return out;}
 let primes=[...new Set(primeFactors(m))],congbad=0;
 if(mod(G-(1+2*m),4*m)!==0 && d%4===0)congbad++;
 for(let p of primes)if(p%2 && d%p===0 && mod(G-(1-2*m),m*p)!==0)congbad++;
 for(let p of primes)if(d%p===0){if(F[p-1]%p!==0||gcd(F[p-1]/p,m)!==1)congbad++;}
 let maps=new Map(), orderbad=0;
 for(let q=1;q<=d;q++)if(d%q===0){let N=m*q,map=new Map(),v=1,e=0;do{v=mod(v*G,N);e++;if(map.has(v))break;map.set(v,e);}while(v!==1);if(e!==q/(q%2?1:2))orderbad++;maps.set(q,map);}
 function inv(a,n){if(n===1)return 0;let x0=1,x1=0,b=n;while(b!==0){let q=Math.floor(a/b),tmp=a%b;a=b;b=tmp;tmp=x0-q*x1;x0=x1;x1=tmp;}if(a!==1)return null;return mod(x0,n);}
 function pow(a,e,n){let r=1;while(e){if(e%2)r=mod(r*a,n);a=mod(a*a,n);e=Math.floor(e/2);}return r;}
 // Explicit proof-path construction for each residue, not an unrestricted BFS.
 let reachbad=0;
 for(let r=0;r<M;r++){
 let g0=gcd(r,d),q=d/g0,N=m*q,lambda=1,product=1;
 for(let p of primeFactors(g0)){lambda=mod(lambda*(F[p-1]/p),N);product=mod(product*F[p-1],M);}
 let iv=inv(lambda,N);if(iv===null){reachbad++;continue;}let target=mod((r/g0)*iv,N),j=target%m||m,scalar=j;
 if(q%2===0&&mod(target-j,2*m)!==0)scalar=(m-j)*(m-1)+m*(m-1)*(m-2)/2;
 let x=(target-scalar)/m;
 let is=inv(mod(scalar,q),q);if(!Number.isInteger(x)||is===null){reachbad++;continue;}
 let s=mod(x*is,q),e=maps.get(q).get(1+m*s);if(e===undefined){reachbad++;continue;}
 let result=mod(mod(pow(G,e,M)*product,M)*scalar,M);if(result!==r)reachbad++;
 }
 return {m,d,K,E,L,transition_checks:checks,transition_bad:bad,direct_DP:b.length,direct_bad:dpbad,reset_basis:K+1,reset_bad:resetbad,congruence_bad:congbad,orders_bad:orderbad,targets:M,target_bad:reachbad};
}
const results=cases.map(([m,d])=>calc(m,d));
console.log(JSON.stringify(results,null,2));
const failed=results.filter(c=>c.transition_bad||c.direct_bad||c.reset_bad||c.congruence_bad||c.orders_bad||c.target_bad);
if(failed.length)throw Error('audit failed for '+failed.map(c=>c.m+','+c.d).join('; '));

