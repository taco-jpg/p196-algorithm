'use strict';
const assert=require('node:assert/strict');
const rv=(x,w=String(x).length)=>BigInt([...x.toString().padStart(w,'0')].reverse().join(''));
const P=(b)=>10n**BigInt(b),b=8,B=P(b),Q=P(4);
const bits=[1,1,1,0,0,0,0,1,1],m=bits.length,W=bits.reduce((a,v,i)=>a+BigInt(v)*B**BigInt(i),0n),M=B**BigInt(m);
assert.equal(m%3,0);assert.notEqual(bits.reduce((a,v)=>a+v,0)%3,0);
for(let i=1;i<m;i++)assert.equal(bits[i],bits[m-i]);
for(let i=2;i<m;i++)assert.ok(bits[i]===bits[i-1]||bits[i-1]===bits[i-2]);
function step(T,D,N){
 const c=T/B,L=T%B,K=D+1n,ell=c.toString().length,J=P(ell);
 if(c<=0n||c>=B*B||K<1n||K>B*B||D>=J)return null;
 let a=(K-1n)/B,k=K-a*B,f=c/B,g=c%B;
 const dep=+(a>0n||f>0n);
 let blocks=[L];
 for(let i=m-1;i>=2;i--){
  let u=BigInt(bits[i-1]),v=BigInt(bits[i]);
  let z=(k-1n)*u+(B-k)*v;
  if(i===2)z-=f;
  else z+=a*BigInt(bits[i-2]-bits[i-1]);
  assert.ok(z>=0n&&z<B);blocks.push(z)
 }
 blocks.push(B-g-1n,B-L-1n);
 assert.equal(N.toString(),String(c)+blocks.map(x=>String(x).padStart(b,'0')).join(''));
 const lam=J-rv(D,ell),Dr=J*(B-1n-rv(L,b))+J-lam-rv(c);
 assert.equal(rv(N),Dr*(M-1n)+lam*(B-1n)*W);
 const Tp=J*B+T-rv(T),Dp=J+D-rv(D,ell),Np=(Tp-Dp)*(M-1n)+(Dp+1n)*(B-1n)*W;
 assert.equal(N+rv(N),Np);
 assert.equal(D%9n,1n);assert.notEqual(N,rv(N));assert.equal(Dp%9n,1n);
 return {T:Tp,D:Dp,N:Np,dep};
}
const delta=2458n,Vbits=[1,0];for(let i=m-1;i>=1;i--)Vbits.push(bits[i],bits[i]);Vbits.push(0,1);
let V=0n,U=0n;for(let i=0;i<Vbits.length;i++){V=V*Q+BigInt(Vbits[i]);U=U*Q+BigInt(i<Vbits.length/2?Vbits[i]:0)}
let N=(Q-1n)*(delta*U+1n),prefix=[String(N)];for(let i=0;i<5;i++){assert.notEqual(N,rv(N));N+=rv(N);prefix.push(String(N))}
let K=11n*delta;for(let i=0;i<3;i++)K+=11n*Q-rv(K);
const D0=(Q-1n)*(Q*K+99n*Q/10n);let T=D0+K-1n,D=K-1n;
assert.equal(N,D0*(M-1n)+K*(B-1n)*W);
let rows=[],steps=0,overlap=0;
for(;;){let c=T/B,ell=String(c).length;rows.push({t:steps,T:String(T),D:String(D),N:String(N),ell});
 const s=step(T,D,N);if(!s)break;
 overlap+=s.dep;steps++;assert.ok(steps<100);
 T=s.T;D=s.D;N=s.N;
}
assert.equal(steps,21);assert.ok(D>=P(String(T/B).length));assert.notEqual(N,rv(N));

function geomN(T,K,L,u,v){return (T+1n)*(P(L)-1n)-K*(P(u)-P(v))}
let Lg=72,u=56,v=24,Kg=D+1n;
assert.equal(N,geomN(T,Kg,Lg,u,v));
let geom=[];
for(let age=21;age<=25;age++){
 let a=String(T).length,d=String(Kg-1n).length,ell=a-(u+v-Lg),g=Lg-u,s=u-v,thi=T/P(v),U=T%P(v),kh=(Kg-1n)/P(g),dl=(Kg-1n)%P(g);
 let high=T-kh,mid=Kg-1n-thi;
 let literal=String(high)+(P(g)-1n-dl).toString().padStart(g,'0')+mid.toString().padStart(s,'0')+(P(v)-1n-U).toString().padStart(v,'0');
 assert.equal(N.toString(),literal);
 const Tp=P(a)+T-rv(T),old_u=u,old_v=v;
 let Kp,shift=0;
 if(d>ell){shift=d-ell;Kp=P(shift)*Kg+P(d)-rv(Kg-1n);u-=shift;v-=shift}
 else Kp=Kg+P(ell)-rv(Kg-1n,ell);
 let ideal=geomN(Tp,Kp,Lg,u,v),actual=N+rv(N);
 assert.notEqual(N,rv(N));
 geom.push({age,L:Lg,u:old_u,v:old_v,T:String(T),K:String(Kg),shift,correction:String(actual-ideal)});
 if(age<25)assert.equal(actual,ideal);
 else assert.equal(actual-ideal,99n*P(71));
 T=Tp;Kg=Kp;N=actual;
}
let A=10n*(T+1n)+99n,C=T+1n;Lg=71;
assert.equal(N,A*P(Lg)-C-Kg*(P(u)-P(v)));
function r(n,e=0){if(e<0)return r(n*P(-e));while(e>0&&n%10n===0n){n/=10n;e--}return {n,e}}
function add(...xs){let e=Math.max(...xs.map(x=>x.e));return r(xs.reduce((a,x)=>a+x.n*P(e-x.e),0n),e)}
function neg(x){return {n:-x.n,e:x.e}}
function sc(x,k){return r(x.n,x.e-k)}
function mul(x,k){return r(x.n*k,x.e)}
function revw(x,w){return x===0n?r(0n):r(rv(x),String(x).length-w)}
function borrowW(A,C,w){assert.ok(A>=C);let n=Math.max(w,String(A).length,String(C).length),a=A,b=C,s=0n,z=0;for(let i=0;i<n;i++){let d=Number(a%10n)-Number(b%10n)-z;z=+(d<0);a/=10n;b/=10n;if(z)s+=P(n-2-i)}assert.equal(z,0);return r(s,n-w)}
function strip(x,exp){assert.ok(x.n>0n);exp-=x.e;let n=x.n;while(n%10n===0n){n/=10n;exp++}return {n,exp}}
let crossed=[];
for(let t=26;t<=32;t++){
 let T=A-1n,U=C-1n,D=Kg-1n,g=Lg-u,s=u-v,b=u+v-Lg,dh=D/P(g),dl=D%P(g),uh=U/P(v),ul=U%P(v),Thi=T-dh,mid=D-uh,a=String(Thi).length,ell=a-b;
 assert.ok(Thi>0n&&mid>=0n&&mid<P(s));
 let literal=String(Thi)+(P(g)-1n-dl).toString().padStart(g,'0')+mid.toString().padStart(s,'0')+(P(v)-1n-ul).toString().padStart(v,'0');assert.equal(literal,String(N));
 let Wh=borrowW(T,dh,a),Wl=borrowW(D,uh,s);
 let Ar=add(r(A),r(P(a)),neg(revw(U,a)),mul(sc(Wl,a+g-Lg),99n)),Cr=add(r(C),r(P(a)),neg(revw(T,a)),neg(mul(Wh,99n))),Kr=add(r(Kg),r(1n,-ell),neg(revw(D,ell)));
 assert.notEqual(N,rv(N));
 if(t===32){assert.ok(Cr.n<0n);crossed.push({t,L:Lg,u,v,Cnext:String(Cr.n),stop:'positive-low-cap guard'});break}
 let An=strip(Ar,Lg),Kn=strip(Kr,u),un=Kn.exp,vn=v+un-u,Ln=An.exp;assert.equal(Cr.e,0);assert.ok(Cr.n>0n);
 let Np=An.n*P(Ln)-Cr.n-Kn.n*(P(un)-P(vn));assert.equal(Np,N+rv(N));
 crossed.push({t,L:Lg,u,v,Ln,un,vn,A:String(A),C:String(C),K:String(Kg)});
 A=An.n;C=Cr.n;Kg=Kn.n;Lg=Ln;u=un;v=vn;N=Np
}
console.log(JSON.stringify({status:'PASS',fixedW:bits.join(''),prefixClocks:5,exactPairSteps:steps,overlapSteps:overlap,geom,crossed,actualProtectedTransitions:37,allCheckedRowsNonpal:true}));
