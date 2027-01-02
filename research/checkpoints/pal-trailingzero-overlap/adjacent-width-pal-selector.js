'use strict';
const assert=require('node:assert/strict');
const R=n=>BigInt([...String(n)].reverse().join('')),F=n=>n+R(n);
function select(s){
 const p=[...s].map(Number),L=p.length;
 if(p.some(x=>![0,1,8,9].includes(x)))return null;
 const z=p.map(x=>+(x>=8));
 if(z[0]||z[L-1])return null;
 let W=p.map((x,i)=>11*x-101*z[i]+10*((z[i-1]||0)+(z[i+1]||0)));
 if(W.some(x=>x<0||x>18)||W[0]===0||(L%2&&W[L>>1]%2))return null;
 return W;
}
function rep(W){let d=W.map(()=>0);let L=W.length;for(let i=0;i<L/2;i++){let j=L-1-i;if(i===j)d[i]=W[i]/2;else{d[i]=Math.max(i===0?1:0,W[i]-9);d[j]=W[i]-d[i];}}return BigInt(d.join(''));}
let total=0,safe=0,doomed=0;
for(let L=2;L<=12;L++)for(let a=0;a<4**(Math.ceil(L/2)-1);a++){
 let digits=[1],v=a;
 for(let i=1;i<Math.ceil(L/2);i++){digits.push([0,1,8,9][v%4]);v=Math.floor(v/4)}
 let p=digits.concat([...digits.slice(0,L>>1)].reverse()),P=BigInt(p.join('')),w=select(p.join(''));
 if(!w)continue;
 let n=rep(w),m=10n*P,y=F(n);assert.equal(String(n).length,L);assert.equal(String(m).length,L+1);assert.equal(y,F(m));assert.equal(y,11n*P);
 assert.notEqual(n,R(n));assert.notEqual(m,R(m));
 if(p.includes(8)||p.includes(9)){assert.notEqual(y,R(y));safe++}else{assert.equal(y,R(y));doomed++}total++;
}
// Exhaustive original numerical equality for small widths, compare selector, including excluded palettes.
let all=0;
for(let L=1;L<=5;L++){
 const a=10**(L-1),b=10**L,targets=new Set();
 for(let n=a;n<b;n++)targets.add(String(F(BigInt(n))));
 for(let h=10**(Math.ceil(L/2)-1);h<10**Math.ceil(L/2);h++){
 let s=String(h),p=s+[...s.slice(0,L>>1)].reverse().join(''),P=BigInt(p),w=select(p);
 assert.equal(!!w,targets.has(String(11n*P)));all++;
 }
}
console.log('PASS',total,'adjacent-width pal aliases,',safe,'protected common successors,',doomed,'pal next; exhaustive',all,'ordinary palindromes widths1..5');
