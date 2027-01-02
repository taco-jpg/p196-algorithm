// Literal decimal replay; finite diagnostic, not an all-time proof.
"use strict";
const rev=n=>BigInt([...n.toString()].reverse().join(""));
const step=n=>n+rev(n), U=m=>(10n**BigInt(m)-1n)/9n;
const ensure=(b,msg)=>{if(!b)throw new Error(msg)};
let cases=0, palCases=0;
for(const j of [1,3,5,7])for(let r=1;r<=9;r++)for(const g of [4,6,8]){
  const mask="0".repeat(j)+Array(r).fill("11").join("0".repeat(g))+"0".repeat(j);
  const S=BigInt(mask),m=mask.length+1,L=m+1,T=91n*S,W=U(L)+T;
  let prev=0,B=[];
  for(const a of [...W.toString()].reverse()){
    const b=+a-prev; ensure(b===0||b===1,"illegal binary quotient");
    B.push(b); prev=b;
  }
  ensure(B.pop()===0,"terminal residue");
  ensure(B.join("")===[...B].reverse().join(""),"not pal");
  const N=90n*BigInt(B.reverse().join(""));
  const G=10n**BigInt(m+1-j)*U(j)+T,F=99n*G;
  for(let d=1n;d<=8n;d++){
    const D=99n*(d*U(m)+S);
    ensure(step(step(N))===F&&step(D)===F,"common future");
    ensure(N.toString().length===L&&D.toString().length===L+1&&F.toString().length===L+2,"width");
    ensure([N,step(N),D,F].every(x=>x!==rev(x)),"unsafe row");
    cases++;
  }
}
for(let r=1;r<=80;r++){
  const A=990n*(1000n**BigInt(2*r)-1n)/999n,F=step(step(A));
  const P=BigInt("189"+"099".repeat(2*r-2)+"0981"),N=10n*P;
  ensure(P===rev(P)&&N!==rev(N)&&step(N)===step(F),"periodic Pal1 alias");
  ensure(A.toString().length===6*r&&F.toString().length===6*r+2,"periodic width");
  palCases++;
}
console.log("PASS",cases,"mixed-mask literal cases;",palCases,"periodic Pal1 aliases");
