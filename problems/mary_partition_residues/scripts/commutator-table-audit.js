// Recompute the commutator table of the archived paper.tex (columns C, C', C^2, K_0) and compare it.
// Usage: node commutator-table-audit.js           prints the eight rows and "Exact match all eight rows."
//        node commutator-table-audit.js --wrong   changes one entry of the stored table; must throw.
const text=x=>console.log(JSON.stringify(x));

function mod(x,M){return ((x%M)+M)%M}
function matmul(A,B,M){return A.map(row=>B[0].map((_,j)=>mod(row.reduce((t,v,l)=>t+v*B[l][j],0),M)))}
function pow(A,N,M){let R=A.map((row,i)=>row.map((_,j)=>i===j?1:0));for(;N;N=Math.floor(N/2)){if(N%2)R=matmul(R,A,M);A=matmul(A,A,M)}return R}
function invmixed(A){for(let a=0;a<16;a++)for(let b=0;b<16;b+=2)for(let c=0;c<8;c++)for(let d=0;d<8;d++){let B=[[a,b],[c,d]],R=matmul(A,B,16);if(R[0][0]===1&&R[0][1]===0&&R[1][0]%8===0&&R[1][1]%8===1)return B}throw Error("inverse")}
function mixedmul(A,B){let R=matmul(A,B,16);return [R[0],R[1].map(x=>x%8)]}
function flat(A){return A.flat().join(",")}
let table=[];for(let m of [2,10])for(let u of [3,7,11,15]){
 let M=j=>[[j%16,m],[j*(j-1)/2%8,(m*(m+1)/2+4+m*(j-1))%8]],T=M(1),Tu=M(u),Td=M(mod(m-u,16));
 let C=[T,Tu,invmixed(T),invmixed(Tu)].reduce(mixedmul),D=[T,Td,invmixed(T),invmixed(Td)].reduce(mixedmul);
 table.push([m,u,flat(C),flat(D),flat(mixedmul(C,C)),flat(mixedmul(D,invmixed(C)))]);
}
// The table as printed in the archived paper.tex.
const paper=[
 [2, 3, "15,4,0,7", "11,12,4,3", "1,8,0,1", "5,8,4,5"],
 [2, 7, "3,12,4,3", "7,4,0,7", "9,8,0,1", "13,8,4,5"],
 [2, 11, "7,4,0,7", "3,12,4,3", "1,8,0,1", "5,8,4,5"],
 [2, 15, "11,12,4,3", "15,4,0,7", "9,8,0,1", "13,8,4,5"],
 [10, 3, "7,4,4,7", "11,12,0,3", "1,8,0,1", "13,8,4,5"],
 [10, 7, "11,12,0,3", "7,4,4,7", "9,8,0,1", "5,8,4,5"],
 [10, 11, "15,4,4,7", "3,12,0,3", "1,8,0,1", "13,8,4,5"],
 [10, 15, "3,12,0,3", "15,4,4,7", "9,8,0,1", "5,8,4,5"]];
if(typeof process!=="undefined"&&process.argv.includes("--wrong"))paper[0][2]="15,4,0,3";
text(table);
table.forEach((row,i)=>{if(JSON.stringify(row)!==JSON.stringify(paper[i]))throw Error("row "+(i+1)+" differs from paper.tex")});
console.log("Exact match all eight rows.");

