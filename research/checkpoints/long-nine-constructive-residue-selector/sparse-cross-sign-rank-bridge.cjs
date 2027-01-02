const assert=require("node:assert/strict");
const R=(n,d=String(n).length)=>BigInt(String(n).padStart(d,'0').split('').reverse().join('')),f=n=>n+R(n);
let cases=0,pal=0,nonpal=0;
for(let j of [1,2,3,8,35])for(let yStr of ["54".repeat(j),"1".repeat(j)+"8".repeat(j),"81".repeat(j)])for(let h of [2*j+5,2*j+12]){
 let y=BigInt(yStr),m=yStr.length,k=y+1n,U=100n*k,X=10n**BigInt(h),Q=X/10n,H=U-1n,P=10n**BigInt(String(H).length),b=P-R(H);
 assert.equal(y+R(y),10n**BigInt(m)-1n);assert.equal(b,k);
 let N=U*Q*(X-1n),V=f(N),W=f(V),ell=R(9n*k,m+1);
 assert.equal(R(N),b*(X-1n));assert.equal(V,k*(X-1n)*(10n*X+1n));
 assert.notEqual(N,R(N));assert.equal(String(N).length,String(V).length);assert.equal(String(V).length,2*h+m+1);
 assert.equal(V%(X-1n),0n);assert.equal(V%(10n*X+1n),0n);
 assert.equal(R(V),10n*k*X*X-ell*X-k);
 assert.equal(W,2n*V+(9n*k-ell)*X);
 let inc=[...yStr].every((d,i)=>i===0||yStr[i-1]<=d);assert.equal(V===R(V),inc);
 if(inc){pal++;assert.equal(W%(X-1n),0n);assert.equal(W%(10n*X+1n),0n);}
 else{nonpal++;assert.notEqual(W%(X-1n),0n);assert.notEqual(W%(10n*X+1n),0n);}
 cases++;
}console.log(JSON.stringify({cases,pal,nonpal}));