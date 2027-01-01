const p=n=>10n**BigInt(n), rev=x=>BigInt([...String(x)].reverse().join('')),dec=a=>a.reduce((s,x,i)=>s+BigInt(x)*p(i),0n);
function construct(hd,m){let r=hd.length,d=r+2,P=p(r),X=p(m),Y=10n*X;
let H=dec(hd),J=dec(hd.slice().reverse()),S=hd.map((x,i)=>{let v=x+(hd[r-2-i]??0);if(v!==0&&v!==9)throw Error("sum");return v/9}),h=Array.from({length:d},(_,i)=>9-(hd[i-2]??0)),f=Array(d).fill(-1),b=Array.from({length:d+1},(_,i)=>i===0||i===d?0:1-(S[i-2]??0));
for(let i=0;i<Math.ceil(d/2);i++){let j=d-1-i,found=false;for(let u=Math.max(0,h[i]-9);u<=Math.min(9,h[i]);u++)for(let v=Math.max(0,h[j]-9);v<=Math.min(9,h[j]);v++){
if(i===j&&u!==v||i===0&&(u!==5||v!==1))continue;
if(+(u+h[j]-v+b[i]>=10)!==b[i+1]||+(v+h[i]-u+b[j]>=10)!==b[j+1])continue;
f[i]=u;f[j]=v;found=true;break}if(!found)return {error:i,h,b};}
let e=h.map((x,i)=>x-f[i]).reverse(),F=dec(f),E=dec(e),A=F+1n,k=P-H,N=(X-1n)*(A*X-E),N1=N+rev(N),want=(Y+1n)*(k*Y-1n-J);
if(N1!==want)throw Error("mismatch");
return {N,N1,H,J,k,F,E,P,Y,clock:N1.toString().length-N.toString().length}}
const assert=require('node:assert/strict');
let cases=0;
for(let k of [3,4,5,8,16])for(let a=1;a<=7;a++)for(let h=a+1;h<=8;h++)for(let m of [6*k+14,8*k+17]){
let r=2*k+2,hd=Array(r).fill(0);hd[k-2]=a;hd[k-1]=h;hd[k+1]=9-h;hd[k+2]=-a;
let q=construct(hd,m);assert.ok(!q.error);let {N,N1,P,H,J,Y,clock}=q,T=p(k-2),U=BigInt(9999*a+990*h-9000),V=BigInt(99990*a+9900*h+900);
assert.equal(H,-U*T);assert.equal(J,V*T);assert.equal(P,1000000n*T*T);assert.equal(clock,1);assert.notEqual(N,rev(N));assert.notEqual(N1,rev(N1));
let K=Y/(T*T),cs=[-1n,-V,-K,(U-V)*K,1000000n*K,U*K*K,1000000n*K*K];
assert.equal(N1,cs.reduce((s,x,i)=>s+x*T**BigInt(i),0n));assert.ok(cs[3]<0n);
cases++;}
console.log(JSON.stringify({cases,clocks:cases,safe:2*cases}));