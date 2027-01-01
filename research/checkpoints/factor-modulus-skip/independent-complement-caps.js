'use strict';
const assert=require('node:assert/strict');
const rv=(x,w=String(x).length)=>BigInt([...x.toString().padStart(w,'0')].reverse().join(''));
const pow=(x,n)=>x**BigInt(n);
function step(N,B,D0,K,W,bits){
 const b=String(B).length-1,m=bits.length,c=D0/(B-1n),A=D0%(B-1n),ell=String(c).length,J=pow(10n,ell),L=D0-c*B+K-1n,D=K-1n;
 if(!(c>0n&&c<B&&K>=1n&&K<=B&&D<J&&L>=0n&&L<B))return null;
 const P=pow(B,m),S=(P-1n)/(B-1n);
 assert.equal(N,D0*(P-1n)+K*(B-1n)*W);
 assert.equal(bits[0],1);assert.equal(bits[1],1);assert.equal(bits[m-1],1);assert.ok(W>0n&&W<S);
 for(let i=1;i<m;i++)assert.equal(bits[i],bits[m-i]);
 let blocks=[L];
 for(let i=m-1;i>=2;i--)blocks.push((K-1n)*BigInt(bits[i-1])+(B-K)*BigInt(bits[i]));
 blocks.push(B-c-1n,B-L-1n);
 let reconstructed=c.toString()+blocks.map(x=>x.toString().padStart(b,'0')).join('');
 assert.equal(reconstructed,N.toString());
 const lam=J-rv(D,ell),Dr=J*(B-1n-rv(L,b))+J-lam-rv(c);
 assert.equal(rv(N),Dr*(P-1n)+lam*(B-1n)*W);
 const Dp=D0+Dr,Kp=K+lam,Np=Dp*(P-1n)+Kp*(B-1n)*W;
 assert.equal(Np,N+rv(N));
 const T=D0+D,Tp=Dp+Kp-1n;
 assert.equal(Tp,pow(10n,b+ell)+T-rv(T));
 assert.equal(Kp-1n,J+D-rv(D,ell));
 assert.equal(D%9n,1n);assert.equal((Kp-1n)%9n,1n);
 assert.notEqual(N,rv(N));
 return {D0:Dp,K:Kp,N:Np,c,A,L,ell};
}
function run(p,bits){
 const Q=pow(10n,p),B=Q*Q,m=bits.length,P=pow(B,m);let W=0n;
 for(let i=m-1;i>=0;i--)W=W*B+BigInt(bits[i]);
 const Dlt=BigInt('2'+'4'.repeat(p/2-1)+'5'.repeat(p/2-1)+'8');
 let K=11n*Dlt;for(let j=0;j<3;j++)K+=11n*Q-rv(K);
 let D0=(Q-1n)*(Q*K+99n*Q/10n),N=D0*(P-1n)+K*(B-1n)*W;
 // Literal balanced singleton payload: outer unequal pairs, interior equal pairs.
 let Vbits=[1,0];for(let i=m-1;i>=1;i--)Vbits.push(bits[i],bits[i]);Vbits.push(0,1);
 let V=0n,U=0n;for(let i=0;i<Vbits.length;i++){V=V*Q+BigInt(Vbits[i]);U=U*Q+BigInt(i<Vbits.length/2?Vbits[i]:0)}
 let actual=(Q-1n)*(Dlt*U+1n);
 for(let i=0;i<5;i++){assert.notEqual(actual,rv(actual));actual+=rv(actual)}
 assert.equal(actual,N);
 let states=[],steps=0;
 while(true){
  const c=D0/(B-1n),A=D0%(B-1n),L=A+K-c-1n;
  states.push({D0:String(D0),K:String(K),c:String(c),A:String(A),L:String(L),width:N.toString().length});
  const s=step(N,B,D0,K,W,bits);
  if(!s)break;
  assert.ok(steps<100*p,'guard termination diagnostic cap');
  N=s.N;D0=s.D0;K=s.K;steps++;
 }
 return {p,bits:bits.join(''),steps,states,firstUnsafeAtExit:N===rv(N)};
}
if(require.main===module){
 let rows=[];
 for(let p of [4,6,8,10,14,20])for(let m of [4,5,6,7,8,9]){
  let h=Math.floor(m/2);for(let mask=0;mask<2**(h-1);mask++){
   let bits=Array(m).fill(0);bits[0]=1;bits[1]=1;bits[m-1]=1;
   for(let j=2;j<=h;j++){let z=(mask>>(j-2))&1;bits[j]=z;bits[m-j]=z}
   if(bits.every(x=>x))continue;rows.push(run(p,bits));
  }
 }
 console.log(JSON.stringify({status:'PASS',cases:rows.length,actualProtectedSteps:rows.reduce((a,r)=>a+r.steps,0),priorFiveClocks:5*rows.length,guardLengthsByP:Object.fromEntries([4,6,8,10,14,20].map(p=>[p,[...new Set(rows.filter(r=>r.p===p).map(r=>r.steps))]])),sample:rows[0]}))
}
module.exports={step,run};
