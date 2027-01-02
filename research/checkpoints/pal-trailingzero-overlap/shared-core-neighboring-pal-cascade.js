'use strict';const rev=n=>BigInt([...String(n)].reverse().join('')),f=n=>n+rev(n),safe=n=>n>0n&&n!==rev(n),p=k=>10n**BigInt(k);let cases=0,steps=0,cols=0;
for(let v=7;v<=35;v++)for(let m=6;m<=45;m++){
 const M=p(m)-1n,U=p(2*v+m+2),W=p(v)*M,B=1099n*M,Q=121n*U/100n+1099n*W/10n;
 if(String(B)!=='1098'+'9'.repeat(m-4)+'8901'||B!==rev(B))throw Error('B');
 if(String(Q)!=='121'+'0'.repeat(v-3)+String(B)+'0'.repeat(v-1))throw Error('word');
 const R=1099n*W+121n;
 const expected=[121n*(U/100n+1n)+12089n*W/10n,121n*(U/10n+1n)+2198n*W,121n*(U+1n)+12089n*W];
 for(let i=0;i<3;i++){const n=Q*p(i),y=expected[i];if(rev(n)!==R||f(n)!==y||!safe(n)||!safe(y)||String(n).length!==2*v+m+3+i||String(y).length!==String(n).length)throw Error([v,m,i]);steps++;cols+=String(n).length;}
 cases++;
}
console.log('PASS',cases,steps,cols);