const assert=require('node:assert/strict');
const p=n=>10n**BigInt(n),R=n=>BigInt([...String(n)].reverse().join('')),f=n=>n+R(n);
const K=(a,b)=>(p(a)-1n)*(p(b)-1n);
let adj=0,clocks=0,ind=0;
for(let w of [4,5,6,7,8,9,10,11,12,18,27,50]){
 let H=p(w),n=179n*K(w,w-1);
 const z=[n,115n*H*H-66n*H+50n,165n*H*H+374n*H-539n,330n*H*H-253n*H+22n,550n*H*H+495n*H-55n,1100n*H*H-11n*H];
 const str=['178'+'9'.repeat(w-4)+'8031'+'0'.repeat(w-4)+'179','114'+'9'.repeat(w-2)+'34'+'0'.repeat(w-2)+'50','165'+'0'.repeat(w-3)+'373'+'9'.repeat(w-3)+'461','329'+'9'.repeat(w-3)+'747'+'0'.repeat(w-3)+'022','55'+'0'.repeat(w-2)+'494'+'9'.repeat(w-2)+'45','10'+'9'.repeat(w)+'89'+'0'.repeat(w)];
 for(let i=0;i<6;i++){assert.equal(String(z[i]),str[i]);assert.notEqual(z[i],R(z[i]));if(i<5){assert.equal(f(z[i]),z[i+1]);clocks++;}}
 assert.equal(f(K(w+2,w+1)),z[5]);adj++;
 for(let s of [2,3,4,7,13]){let a=w+s,b=w,H=p(a),T=p(b),k=K(a,b),k2=K(a,b+2);
  assert.equal(f(k),11n*(T/10n)*(H-1n));assert.equal(f(k2),110n*T*(H-1n));
  let x=30n*k;
  const g=[(H-1n)*(33n*T-22n),(H-1n)*(55n*T+55n),(H-1n)*110n*T];
  assert.notEqual(x,R(x));
  for(let y of g){assert.equal(f(x),y);assert.notEqual(y,R(y));x=y;clocks++}
  ind++;
 }
}
console.log(JSON.stringify({adjacent179cases:adj,independent30cases:ind,physicalClocks:clocks}));