
"use strict";
const assert=(x,m)=>{if(!x)throw Error(m)};
const pow=k=>10n**BigInt(k), len=x=>String(x<0n?-x:x).length;
const rev=x=>BigInt([...String(x)].reverse().join(""));
const mod=(x,m)=>(x%m+m)%m;
function step(A,B,V,S,T,P,Y) {
  // integer auxiliary A=Sa etc; input/output scaled exactly, actual decimal reversal.
  const Q=P/T, ST=S*T;
  assert(P> T*A+1n && P>T*(B<0n?-B:B)+1n && P>(V<0n?-V:V)+1n,"internal guard");
  let eps0=+(V>0n || (V===0n&&B<0n)), eps1=+(B>=0n);
  const h=A-BigInt(V<BigInt(eps1)), topLow=mod(V-BigInt(eps1),P);
  assert(h>0n||topLow>=P/10n,"leading width guard");
  const d=h===0n?0:len(h);
  const n0=(A*P+V)*Y*Y-(B*P+T*A)*Y+T*B-V*P;
  assert(n0%ST===0n,"integral");
  const n=n0/ST;
  assert(n>0n&&len(n0)===2*(len(Y)-1)+(len(P)-1)+d,"true width");
  const K=pow(Math.max(0,len(A)-d,len(B)-d,len(V)-d));
  const R=x=>{assert(x>=0n,"R nonnegative");let z=rev(x)*K;
    if(d>=len(x))return z*pow(d-len(x));
    let D=pow(len(x)-d);assert(z%D===0n,"padded rational exact");return z/D;};
  const Phi=x=>{assert(x>0n,"Phi positive");return K*pow(d)-R(x-1n);};
  const aadd=B>=0n?R(B):Phi(-B);
  const badd=eps0?R(A):-Phi(A);
  const vadd=B>=0n?(V>0n?Phi(V):R(-V)):(V>=0n?-R(V):-Phi(-V));
  let An=A*K+S*aadd, Bn=B*K+S*badd,Vn=V*K+ST*vadd;
  let S2=S*K, n1=((An*P+Vn)*Y*Y-(Bn*P+T*An)*Y+T*Bn-Vn*P)/(S2*T);
  assert(n1===n+rev(n),"literal arithmetic");
  assert(n!==rev(n),"safe source");
  return {A:An,B:Bn,V:Vn,S:S2,n,n1,d};
}
function run(){
  let generic=0, clocks=0, pulses=0;
  const selected=[
    [42,76,51,1,10],[42,76,-51,1,10],[81,94,-51,1,10],
    [89,-45,43,1,10],[120,-930,-101,1,10],[120,-930,101,1,10],
    [11,0,0,1,10],[11,0,-2,1,10],[11,-1,0,1,10],
    [1,1,-1,1,10],[1,-1,0,1,10],[100,90,-99,1,10],
    [810,940,-510,10,100],[1240,-8900,33000,100,1000],
    [31,-41,0,1,100],[54,0,54,1,10]
  ];
  for(const sample of selected){
    const [A,B,V,S,T]=sample.map(BigInt),r=Math.max(len(T*A),len(T*B),len(V))+2;
    const P=pow(r),Y=pow(4*r+len(S*T)+3);
    step(A,B,V,S,T,P,Y);generic++;clocks++;
  }
  for(let k of [1,2,3,4,8,14,30,80]){
    const L=(pow(2*k)-1n)/99n,P=pow(2*k+12),Y=pow(8*k+55);
    const rows=[[42n*L,76n*L,-51n*L],[109n*L,-(89n*L+11n)/10n,99n*L],[110n*L+99n,(8822n*L+88n)/10n,-9801n*L]];
    let prior=null;
    for(let i=0;i<2;i++){let r=step(...rows[i],1n,10n,P,Y);
      if(prior!==null)assert(prior===r.n,"true chain");
      assert(r.A===rows[i+1][0]*r.S&&r.B===rows[i+1][1]*r.S&&r.V===rows[i+1][2]*r.S,"two-sign pulse");
      prior=r.n1;clocks++;
    }
    assert(prior!==rev(prior),"final safe pulse");
    pulses++;
  }
  for(let k of [3,4,5,8,15,30,60])for(let x of [1n,4n,8n]){
    let X=pow(k),R=(X-1n)/9n,P=pow(k+10),Y=pow(4*k+50);
    const rows=[[x*R,(9n-x)*R,-5n*R],[9n*R,-X/10n-1n,45n*R],
      [2n*X-2n,9n*X/10n-2n,-(X-1n)],
      [11n*X-22n,-11n*X/10n-11n,99n*(X-1n)],
      [110n*X-132n,869n*X/10n-110n,-11n*(X-1n)]];
    let prior=null;
    for(let i=0;i<4;i++){let r=step(...rows[i],1n,10n,P,Y);
      if(prior!==null)assert(prior===r.n,"true chain");
      assert(r.A===rows[i+1][0]*r.S&&r.B===rows[i+1][1]*r.S&&r.V===rows[i+1][2]*r.S,"four-sign pulse");
      assert(r.d===[k,k,k+1,k+2][i],"true cap width");
      prior=r.n1;clocks++;
    }
    assert(prior!==rev(prior),"final safe pulse");pulses++;
  }
  return {generic,pulses,clocks};
}
console.log(JSON.stringify(run()));
