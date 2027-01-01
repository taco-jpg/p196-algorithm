'use strict';
const assert=require('node:assert/strict');
const rev=(x,w=String(x).length)=>BigInt([...x.toString().padStart(w,'0')].reverse().join(''));
const pow=(x,n)=>x**BigInt(n),Qp=p=>pow(10n,p);
function borrowWalk(H,p){
 const Q=Qp(p),d=H.toString().length,h=[...H.toString()].reverse().map(Number),w=d+p;
 let digits=[],B=[0],b=0,W=0n;
 for(let i=0;i<w;i++){let a=(h[i-p]??0)-(h[i]??0)+(i<p?9:0),x=a-b;b=+(x<0);digits.push(x+10*b);B.push(b)}
 assert.equal(b,0);let N=BigInt(digits.reverse().join(''));
 assert.equal(N.toString().length,w);assert.equal(N,(Q-1n)*(H+1n));
 for(let i=1;i<w;i++)if(B[i])W+=pow(10n,w-1-i);
 assert.equal(rev(N),(Q-1n)*(pow(10n,d)-rev(H))+99n*W);
 return {N,W,B};
}
function palPayload(bits,p){
 const m=bits.length,Q=Qp(p);
 assert.equal(m%2,0);assert.ok(m>=4);assert.equal(bits[0],1);assert.equal(bits[1],0);assert.deepEqual(bits,bits.slice().reverse());
 let U=0n,V=0n;
 for(let i=0;i<m;i++){V=V*Q+BigInt(bits[i]);U=U*Q+BigInt(i<m/2?bits[i]:0)}
 assert.equal(V,U+rev(U,m*p)/pow(10n,p-1)); // reversal of numeric U block bits multiplies by10^(p-1)
 return {Q,m,U,V};
}
function check(p,bits){
 assert.equal(p%2,0);assert.ok(p>=4);
 const {Q,m,U,V}=palPayload(bits,p),R=Q*Q,M=pow(Q,m);
 const D=BigInt('2'+'4'.repeat(p/2-1)+'5'.repeat(p/2-1)+'8');
 assert.equal(D+rev(D,p),11n*Q/10n);
 const H0=D*U,w0=borrowWalk(H0,p),H1=M+D*V,w1=borrowWalk(H1,p);
 assert.equal(w0.N+rev(w0.N),w1.N);
 let K=11n*D,N2=w1.N+rev(w1.N);assert.equal(N2,(Q-1n)*K*V);
 assert.equal(N2%(R-1n),0n);
 let ns=[w0.N,w1.N,N2],ks=[K],carry=w0.B.length-1+w1.B.length-1;
 for(let a=0;a<2;a++){
  let T=K%Q,c=K/Q,t=T%10n;
  assert.ok(1n<=c&&c<=9n&&T+c<Q&&t>c);
  let H=K*V-1n,walk=borrowWalk(H,p);
  let Z=0n;for(let i=0;i<m-1;i++)if(bits[m-1-i]&&bits[m-2-i])Z+=pow(Q,i);
  let J=rev(T+c,p)-rev(T,p)-c*Q/10n;
  assert.equal(rev(H),(10n*rev(T,p)+c)*V+10n*J*Z-M);
  assert.equal(99n*walk.W/(Q-1n),11n*Q*V-11n*M+10n*J*Z);
  assert.equal(99n*walk.W%(Q-1n),0n);
  let K1=11n*Q+K-rev(K,p+1),N1=walk.N+rev(walk.N);
  assert.equal(N1,(Q-1n)*K1*V);assert.equal(N1%(R-1n),0n);
  ns.push(N1);ks.push(K1);K=K1;carry+=walk.B.length-1;
 }
 for(let n of ns)assert.notEqual(n,rev(n));
 return {p,bits:bits.join(''),carry,ks:ks.map(String),ns:ns.map(String)};
}

function release(p,bits){
 const base=check(p,bits),{Q,m,U,V}=palPayload(bits,p),R=Q*Q,M=pow(Q,m),K=BigInt(base.ks[2]),c=K/Q,T=K%Q;
 assert.equal(c,9n);assert.equal(T%10n,1n);assert.ok(T+c<Q);
 let S=0n,G=0n,Z=0n,s=0,g=0;
 for(let i=0;i<m;i++){let j=m-1-i,b=bits[j],l=(bits[j-1]??0),r=(bits[j+1]??0),ss=+(b===1&&l===0&&r===0),gg=+(b===0&&l===1&&r===1);S+=BigInt(ss)*pow(Q,i);G+=BigInt(gg)*pow(Q,i);s+=ss;g+=gg;if(i<m-1&&b&&(bits[j-1]??0))Z+=pow(Q,i)}
 const H=K*V-1n,walk=borrowWalk(H,p),J=rev(T+c,p)-rev(T,p)-c*Q/10n;
 assert.equal(rev(H),(10n*rev(T,p)+c)*V+10n*J*Z-M);
 assert.equal(99n*walk.W,(Q-1n)*(11n*Q*V-11n*M+10n*J*Z)+(99n*Q/10n)*(S-G));
 const K3=11n*Q+K-rev(K,p+1),N5=walk.N+rev(walk.N);
 assert.equal(N5,(Q-1n)*K3*V+(99n*Q/10n)*(S-G));
 assert.equal(N5.toString().length,(m+1)*p+2);
 assert.equal(N5.toString()[0],'1');assert.equal(N5%10n,8n);
 assert.notEqual(N5,rev(N5));
 if(s===g)assert.equal(N5%(R-1n),0n);
 return {...base,N5:String(N5),K3:String(K3),S:String(S),G:String(G),s,g,carry:base.carry+walk.B.length-1,balanced:s===g};
}
function special(p,k,r){
 const bits=[...Array.from({length:k},()=>[1,0]).flat(),...Array(2*r).fill(1),...Array.from({length:k},()=>[0,1]).flat()];
 const z=release(p,bits),Q=Qp(p),R=Q*Q,P=pow(R,k+r),Sk=(pow(R,k)-1n)/(R-1n),K3=BigInt(z.K3),C=K3+(Q-1n)*(Q*K3+99n*Q/10n)*Sk;
 assert.ok(z.balanced);assert.equal(BigInt(z.N5),(P-1n)*C);assert.ok(1n<C&&C<P);assert.equal(C%9n,2n);
 return {...z,P:String(P),C:String(C)};
}
if(require.main===module){
 let rows=[],specials=[];
 for(let p of [4,6,8,10,14,20])for(let h=2;h<=7;h++)for(let mask=0;mask<2**(h-2);mask++){
  const left=[1,0,...Array.from({length:h-2},(_,i)=>(mask>>i)&1)],V=[...left,...left.slice().reverse()];
  rows.push(release(p,V));
 }
 for(let p of [4,6,8,14,20])for(let k of [1,2,4])for(let r of [1,2,5])specials.push(special(p,k,r));
 console.log(JSON.stringify({status:'PASS',arbitraryCases:rows.length,balancedCases:rows.filter(x=>x.balanced).length,specialCases:specials.length,actualSteps:5*(rows.length+specials.length),nonpalRows:6*(rows.length+specials.length),allCarryColumns:[...rows,...specials].reduce((a,r)=>a+r.carry,0),sample:specials[1]}));
}
module.exports={check,release,special};
