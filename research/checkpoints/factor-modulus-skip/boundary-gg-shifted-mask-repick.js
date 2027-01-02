"use strict";
const assert=require("node:assert/strict");
const x=10n,pow=n=>x**BigInt(n),U=n=>(pow(n)-1n)/9n;
const rev=n=>BigInt([...n.toString()].reverse().join(""));
const R=(p,n)=>BigInt([...n.toString().padStart(p,"0")].reverse().join(""));
const phi=(p,n)=>pow(p)-R(p,n-1n),f=n=>n+rev(n);
const W=(H,Z,C,E,D)=>C*Z+(E-C)*H+C-D;
let count=0,safe=0,ports=0;
for(let a=2;a<=18;a++){
  const X=pow(a-2),Q=pow(a),P=Q/10n,p=a+2,A=8n*U(a),C=Q-1n,B=A+4n;
  const V=2n*U(a-2),Cp=2n*Q+100n*V+9n,Ep=8000n*X-21n,Dp=1110n*X+118n;
  const L=(1480n*X+5n)/9n,Cs=10n*L,Es=8000n*X-20n,Ds=2110n*X+118n;
  const e=800n*X-2n,d=630n*X+113n;
  assert.equal(L-1n,BigInt("16"+"4".repeat(a-1)));
  assert.equal(R(a+1,L-1n),(4000n*X+149n)/9n);
  assert.equal(Cs+phi(p,Cs),11n*(2n*Q-1n));
  assert.equal(Cp+phi(p,Cp),Cs+phi(p,Cs));
  assert.equal(Es+phi(p,Ds),Ep+phi(p,Dp));
  assert.equal(Ds+phi(p,Es),Dp+phi(p,Ep));
  assert.equal(R(p,Es-1n)-R(p,Ep-1n),1000n*X);
  assert.equal(R(p,Ds-1n)-R(p,Dp-1n),1n);
  assert(Cs>0n&&Cs<pow(p)&&Ds>0n&&Ds<=pow(p)&&Es-1n>=pow(p-1)&&Es-1n<pow(p));
  assert(L>0n&&L<pow(p-1)&&d>0n&&d<pow(p-1)&&e-1n>=pow(p-2)&&e-1n<pow(p-1));
  for(let k=1;k<=7;k++){
    for(let off=0;off<4;off++){
      const runs=Array.from({length:k},(_,i)=>a+3+off+Math.min(i,k-1-i)%3);
      const gaps=Array.from({length:k-1},(_,i)=>a+3+off+Math.min(i,k-2-i)%2);
      let str="";
      for(let i=0;i<k;i++){str+="1".repeat(runs[i]);if(i<k-1)str+="0".repeat(gaps[i]);}
      assert.equal(str,[...str].reverse().join(""));
      const ell=str.length,S=BigInt(str),H=pow(ell),Z=9n*S;
      const N=A*10n*H-B+C*Z,N1=f(N),N2=f(N1);
      assert.equal(N1,(17n*Q-P-11n)*H+(2n*Q+9n)*Z+7n-11n*P);
      assert.equal(N2,(87n*Q-P-121n)*H+11n*(2n*Q-1n)*Z-132n-11n*P);
      const Np=W(H,Z,Cp,Ep,Dp),Ns=W(H,Z,Cs,Es,Ds),shift=W(10n*H,10n*Z,L,e,d);
      assert.equal(f(Np),N2);assert.equal(f(Ns),N2);assert.equal(Ns,shift);
      assert.equal(R(ell+1,10n*S),S);
      assert.equal(rev(Ns),phi(p,Cs)*Z+(R(p,Cs-1n)-R(p,Ds-1n))*H+R(p,Es-1n)-R(p,Cs-1n));
      for(const [n,width] of [[N,ell+a+1],[N1,ell+a+2],[N2,ell+a+3],[Np,ell+a+2],[Ns,ell+a+2]]){
        assert.equal(n.toString().length,width);assert.notEqual(n,rev(n));safe++;
      }
      count++;ports+=2*k;
    }
  }
}
console.log(JSON.stringify({status:"PASS",cases:count,safeRows:safe,stockBoundaries:ports}));