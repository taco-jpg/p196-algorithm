const assert=require('node:assert/strict');
const rev=s=>[...s].reverse().join(''),f=n=>n+BigInt(rev(String(n))),p10=n=>10n**BigInt(n);
const raw=n=>{let a=[...String(n)].reverse().map(Number);return a.map((v,i)=>v+a[a.length-1-i])};
let checked=0,special=0;
for(let s=3;s<=11;s++)for(let t=1;t<=3;t++)for(let delta=1;delta<=s-2;delta++){
 const r=2*t*s,A=r-delta,a=A-1,d=r-a+2,L=A+r+2;
 assert(a>=d&&d>=4);
 const R=p10(r),N=55n*p10(a)*(R-1n),Y=f(N),M=f(Y);
 assert.equal(M,2n*N);assert(![N,Y,M].some(x=>String(x)===rev(String(x))));
 assert.deepEqual([String(Y).length-String(N).length,String(M).length-String(Y).length],[0,1]);
 const S=raw(M);assert.equal(S.length,L);
 let p=[];for(let i=0;i<L;i++)p.push(S[i]-(i<s?0:p[i-s]));
 assert(p.every(x=>x>=0&&x<=9));assert(p.slice(-s).every(x=>x===0));p=p.slice(0,L-s);assert.deepEqual(p,p.slice().reverse());
 const P=BigInt(p.slice().reverse().join('')),alias=p10(s)*P;
 assert.notEqual(String(alias),rev(String(alias)));assert.deepEqual(raw(alias),S);assert.equal(f(alias),f(M));
 assert.equal(f(M),11n*(R-1n)*(p10(A)+9n));
 if(t===1&&delta===1){let C=11n*(p10(s)-1n);assert.equal(String(P),String(C)+'0'.repeat(s-3)+rev(String(C)));special++}
 checked++;
}
console.log(JSON.stringify({checked,special,scope:'general same-width Pal1 rank-s alias of verified FG 2N'}));
