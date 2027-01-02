'use strict';
// All-width proof in companion note; this finite diagnostic checks formulas.
const assert=require('node:assert/strict'), rev=n=>BigInt([...String(n)].reverse().join('')),p=i=>10n**BigInt(i);
let full=0,short=0,inPalette=0,collapse=0;
for(let d=1;d<=7;d++)for(let j=0;j<4*5**(d-1);j++){
 const s=String(1+Math.floor(j/5**(d-1)))+(d===1?"":(j%5**(d-1)).toString(5).padStart(d-1,'0'));
 const b=[...s].reverse().map(Number),B=BigInt(s),N=99n*B,L=d+2;
 let w=0,W=0n,nn=0n;
 for(let i=0;i<L;i++){let a=(b[i-2]||0)-(b[i]||0)-w;w=+(a<0);let z=a+10*w;if(w&&i<L-1)W+=p(L-2-i);nn+=BigInt(z)*p(i);}
 assert.equal(nn,N);assert.equal(w,0);
 let S=String(N).length===d+1;
 if(S)short++;else full++;
 let z=N+rev(N),q=z/99n,formula=B+(W-rev(B))/(S?10n:1n);
 assert.equal(z%99n,0n);assert.equal(formula,q);
 if(!/[5-9]/.test(String(q))){inPalette++;assert(!/[3-9]/.test(String(q)));collapse++;}
}
assert.deepEqual([full,short,inPalette,collapse],[77304,820,4347,4347]);
console.log('PASS',full,'full',short,'short',inPalette,'C4 steps all collapse to C2');
