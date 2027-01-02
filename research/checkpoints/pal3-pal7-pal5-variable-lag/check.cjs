const assert=require('node:assert/strict');
const rev=x=>BigInt(String(x).split('').reverse().join('')), f=x=>x+rev(x), pow=n=>10n**BigInt(n);
const raw=x=>{const w=String(x);return [...w].map((d,i)=>+d+ +w.at(-1-i));};
const nonpal=x=>assert.notEqual(x,rev(x));
const integ=(q,s)=>{let p=[];for(let i=0;i<q.length;i++){let x=q[i]-(p[i-s]||0);assert(x>=0&&x<=9);p.push(x);}assert(p.slice(-s).every(x=>x===0));let v=p.slice(0,-s).join('');assert.equal(v,[...v].reverse().join(''));return BigInt(v)*pow(s);};
const fold=(q,c)=>[...q,...(c===null?[]:[c]),...q.slice().reverse()];
let cases=0,clocks=0,aliases=0,safe=0;
for(let n of [2,3,4,5,7,8,11,12,15,21,30]){
 const r=4*n,R=pow(r),u=n-2,E='7425'.repeat(n-1)+'747747'+'5247'.repeat(n-1), O='7425'.repeat(n-1)+'79497'+'5247'.repeat(n-1);
 const A='39'+'09'.repeat(2*u+1)+'069', C=10n*BigInt(A+[...A].reverse().join(''));
 const ne=100n*BigInt(E),no=100n*BigInt(O);
 assert.equal(C*11n,10n*(R-1n)*(43n*R/1000n-23n));
 assert.equal(no*101n,100n*(R-1n)*(3n*R/40n+53n));
 assert.equal(ne*101n,100n*(R-1n)*(3n*R/4n+53n));
 assert.deepEqual(raw(C),fold([3,12,...Array(r-5).fill(9),6,15],18));
 assert.deepEqual(raw(f(C)),raw(no));assert.equal(f(f(C)),f(no));clocks+=2;
 for(const [x,c,num9,a9,c1,a2]of [[ne,null,r-4,r-2,null,8],[no,18,r-5,r-3,18,null]]){
  assert.deepEqual(raw(x),fold([7,4,...Array(num9).fill(9),14,11],c));
  const v=f(x),w=f(v),z=f(w);assert.equal(String(v).length,String(x).length);assert.equal(String(w).length,String(x).length+1);
  assert.deepEqual(raw(v),fold([14,...Array(num9+2).fill(9),4],c1));
  assert.deepEqual(raw(w),c===null?fold([5,4,...Array(r-3).fill(9),14],8):fold([5,4,...Array(r-4).fill(9),14,13],null));
  const a=c===null?r-1:r-2;
  assert.equal(z,55n*(R-1n)*(pow(a)+1n));
  const b=c===null?r-2:r-3;
  assert.equal(v,(R-1n)*(75n*pow(b)+53n));
  assert.equal(f(75n*pow(b)*(R-1n)),v);
  assert.equal(f(55n*pow(a)*(R-1n)),z);
  for(const m of [x,v,w,z,75n*pow(b)*(R-1n),55n*pow(a)*(R-1n)]){nonpal(m);safe++;}
  clocks+=3;cases++;
  for(let s=5;s<=r/2;s++)if(r%(2*s)===0){
   const p7=integ(raw(x),s),p5=integ(raw(w),s);
   assert.equal(f(p7),v);assert.equal(f(p5),z);
   let J=0n;for(let j=0;j<r/(2*s);j++)J+=pow(2*s*j);
   assert.equal(p5,55n*pow(s)*(pow(s)-1n)*J*(pow(a)+1n));
   nonpal(p7);nonpal(p5);safe+=2;aliases+=2;
  }
 }
 nonpal(C);nonpal(f(C));safe+=2;
}
console.log(JSON.stringify({cases,clocks,aliases,safe}));