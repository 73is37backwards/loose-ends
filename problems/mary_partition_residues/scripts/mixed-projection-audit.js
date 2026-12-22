const text=x=>console.log(JSON.stringify(x));

function mod(x,M){return ((x%M)+M)%M}
function matmul(A,B,M){return A.map(row=>B[0].map((_,j)=>mod(row.reduce((t,v,l)=>t+v*B[l][j],0),M)))}
function pow(A,N,M){let R=A.map((row,i)=>row.map((_,j)=>i===j?1:0));for(;N;N=Math.floor(N/2)){if(N%2)R=matmul(R,A,M);A=matmul(A,A,M)}return R}
function run(m,a,e){
 let Q=2**a,q=Q*e,M=m*q,K=Math.max(a,Math.ceil(Math.log2(e))),D=K+2;
 function poly(){return Array(K+2).fill(0)}function one(){let a=poly();a[0]=1;return a}
 function add(A,B){return A.map((x,i)=>mod(x+B[i],M))}
 function scale(A,c){return A.map(x=>mod(x*c,M))}
 function mul(A,B){return A.map((_,i)=>mod(A.slice(0,i+1).reduce((s,x,j)=>s+x*B[i-j],0),M))}
 let X=one();X[1]=1;let powers=[one()];for(let i=1;i<=m;i++)powers.push(mul(powers.at(-1),X));
 let Y=powers[m].slice();Y[0]=mod(Y[0]-1,M);
 let Ypow=[one()];for(let i=1;i<=K;i++)Ypow.push(mul(Ypow.at(-1),Y));
 let As=[poly()],Ds=[poly()];for(let r=1;r<=m;r++){As.push(add(mul(As.at(-1),X),scale(one(),r)));Ds.push(add(mul(Ds.at(-1),X),one()))}
 function Z(i){let z=Ypow[i];return add(scale([...z.slice(1),0],m),mul(As[m],z))}
 function digit(j){
 let r=j-1,cols=[];cols.push([j,...As[r].slice(0,K+1)]);
 for(let i=0;i<=K;i++){let p=mul(powers[r],Z(i));if(i===0)p=add(p,scale(Ds[r],m));cols.push([i===0?m:0,...p.slice(0,K+1)])}
 return cols[0].map((_,i)=>cols.map(c=>c[i]))
 }
 let F=digit(1),N=Q*8*(K+1),E=pow(F,N,M),EE=matmul(E,E,M);
 for(let i=0;i<D;i++)for(let j=0;j<D;j++)if(mod(E[i][j]-EE[i][j],i===0?M:q)!==0)throw Error("idem "+m+","+a+","+e);
 let h0=E[1][1]%Q;let vi=Array.from({length:Q},(_,i)=>i).find(i=>h0*i%Q===1);if(vi===undefined)throw Error("H");
 let H=Array.from({length:K+1},(_,i)=>{let b=mod(E[i+1][1]*vi,Q);for(let t=b;t<q;t+=Q)if(t%e===0)return t;throw Error("crt")});
 let cols=[[1,...Array(K+1).fill(0)],[0,...H]],input=cols[0].map((_,i)=>cols.map(c=>c[i]));
 let G=[];for(let j=1;j<=m;j++){let mat=matmul(matmul(E,digit(j),M),input,M);for(let i=1;i<D;i++)for(let l=0;l<2;l++)if(mod(mat[i][l]-H[i-1]*mat[1][l],q)!==0)throw Error("line");G.push([mat[0][0],mat[0][1],mat[1][0]%Q,mat[1][1]%Q])}
 let seen=new Uint8Array(M*Q),xs=new Uint8Array(M),queue=[Q];seen[Q]=1;xs[1]=1;let count=1;
 for(let h=0;h<queue.length;h++){let id=queue[h],x=Math.floor(id/Q),y=id%Q;
 for(let [p,r,s,t] of G){let X=mod(p*x+r*y,M),Y=mod(s*x+t*y,Q),I=X*Q+Y;if(!seen[I]){seen[I]=1;queue.push(I);if(!xs[X]){xs[X]=1;count++}}}}
 let missing=[];for(let x=0;x<M;x++){let want=m!==6||![7,11].includes(x%12);if(Boolean(xs[x])!==want)missing.push(x)}
 if(missing.length)throw Error(JSON.stringify({m,a,e,missing:missing.slice(0,20)}));
 return {m,a,e,N,K,M,residues:count,states:queue.length};
}
let cases=[[6,3,1],[6,5,9],[6,6,27],[10,3,1],[10,5,25],[14,4,49],[18,4,27],[22,3,121],[26,4,13],[30,4,45],[34,3,17],[38,3,19],[42,4,21],[46,3,23],[50,3,25]];
let total=0;for(let c of cases){let x=run(...c);text(x);total+=x.states}text({total});

