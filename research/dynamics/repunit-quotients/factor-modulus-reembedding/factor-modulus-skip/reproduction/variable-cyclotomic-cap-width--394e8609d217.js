'use strict';
const assert=require('node:assert/strict');
const ten=n=>10n**BigInt(n), rev=(x,p=x.toString().length)=>BigInt(x.toString().padStart(p,'0').split('').reverse().join('')), phi=q=>q*q-q+1n;
const F=n=>n+rev(n);
function fullQ(n){let a=n.toString();return Array.from({length:(a.length+1)>>1},(_,i)=>+a[i]+ +a[a.length-1-i]);}
function elemF(q){let out=new Set;for(let l=0;l<2;l++)for(let h=0;h<2;h++)out.add((q+l)%10+(q+h)%10);return [...out]}
function N(p,d,B){let Q=ten(p),L=ten(d-1);return B*phi(Q)+11n*L*(Q-1n)}
let identities=0,flat=0,growth=0,narrow=0,wide=0,close=0,actualColumns=0,compPairs=0,narrowG=0,narrowF=0;
for(let p=1;p<=19;p++)for(let d=1;d<=p;d++){
  let Q=ten(p),L=ten(d-1),D10=10n*L;
  const samples=new Set([L,L+1n,2n*L,3n*L,5n*L,9n*L,D10-1n,...(d>=2?[(D10+8n)/6n, L+(d>=3?98n:8n),2n*L+(d>=3?98n:8n)]:[])]);
  for(let B of samples){if(B<L||B>=D10)continue;
    let n=N(p,d,B),S=B+rev(B,d),n1=F(n),s=n.toString();
    assert.equal(s.length,2*p+d);assert.equal(rev(n),rev(B,d)*phi(Q));assert.notEqual(n,rev(n));
    assert.equal(n1,S*phi(Q)+11n*L*(Q-1n));identities++;
    const E=B-L, e=E.toString().padStart(d,'0');
    assert.equal(s,B.toString()+'0'.repeat(p-d)+(D10-1n-E).toString().padStart(d,'0')+'9'.repeat(p-d)+e);
    if(S<D10){assert.equal(n1,N(p,d,S));flat++;continue;}
    growth++;assert.equal(n1.toString().length,2*p+d+1);let T=S-D10;
    if(T<L){
      narrow++;assert(T%10n===0n||T%10n===9n);
      let K=rev(T,d-1),r1=100n*(K+1n)*phi(Q)-99n;
      assert.equal(rev(n1),r1);assert.equal(F(n1),(S+100n*(K+1n))*phi(Q)+11n*L*(Q-1n)-99n);
      let q1=fullQ(n1),q2=fullQ(F(n1)),m=d-1;
      if(p-d>=1&&d>=3){
        let t=T.toString().padStart(m,'0').split('').map(Number);
        assert.equal(q1[0],1+t[m-1]);assert.equal(q1[1],t[m-2]);
        for(let i=2;i<=m-1;i++)assert.equal(q1[i],t[i-2]+t[m-1-i]);
        assert.equal(q1[m],9+t[m-2]);assert.equal(q1[m+1],9+t[m-1]);
        assert.equal(q1[p],9-t[m-1]);assert.equal(q1[p+1],9-t[m-2]);
        for(let r=1;d+1-2*r>=1;r++){
          let i=r===1?m:m-r+1;assert.equal(q1[p+r],18-q1[i]);compPairs++;
          if(T%10n===0n){assert.equal(F(n1).toString().length,n1.toString().length);narrowF++;}
          else if(p-d>=3){assert.equal(F(n1).toString().length,n1.toString().length+1);assert.notEqual(q2[m+2],q2[m+3]);narrowG++;}
        }
      }
    }else if(S===11n*L){
      close++;assert.equal(n1,11n*L*Q*Q);assert.equal(F(n1),rev(F(n1)));
    }else{
      wide++;let U=S-11n*L,delta=rev(U,d)-rev(U-1n,d),r1=10n*rev(U,d)*phi(Q)+(100n*L+10n*delta)*(Q-1n)+11n;
      assert.equal(rev(n1),r1);assert.equal(F(n1),(S+10n*rev(U,d))*phi(Q)+(111n*L+10n*delta)*(Q-1n)+11n);
    }
    // Independent carry replay on the actual source and first successor.
    for(let a of [n,n1]){
      let digs=a.toString().split('').reverse().map(Number),c=0,out=[];
      for(let i=0;i<digs.length;i++){let t=digs[i]+digs[digs.length-1-i]+c;out.push(t%10);c=Math.floor(t/10);actualColumns++;}
      if(c)out.push(c);assert.equal(BigInt(out.reverse().join('')),F(a));
    }
  }
}
assert.deepEqual(Array.from({length:19},(_,q)=>q).filter(q=>elemF(q).includes(9)),[4,9,14]);for(let q of [4,9,14])for(let z of [16,17])assert(!elemF(18-q).includes(z));
console.log(JSON.stringify({identities,flat,growth,narrow,wide,immediatePalindrome:close,actualColumns,compPairs,narrowG,narrowF}));
