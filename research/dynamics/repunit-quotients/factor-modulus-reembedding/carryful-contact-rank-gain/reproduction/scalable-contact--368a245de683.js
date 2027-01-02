const assert=require('node:assert/strict');
const p=n=>10n**BigInt(n),rev=n=>BigInt([...String(n)].reverse().join(''));
function norm(n,k){while(k&&n%10n===0n){n/=10n;k--}return [n,k]}
function value(u,v,k,P,Y,T){let S=p(k),num=(u*S*P+v)*Y*Y-u*S*(P+T)*Y-v*P+T*u*S,den=T*S;assert.equal(num%den,0n);return num/den}
function step(u,v,k,T){let S=p(k),U=u*S,d=U.toString().length,z=v-1n,h=z.toString().length,K=Math.max(k,h-d,0),vr=v*p(K-k)+T*(p(d+K)-rev(z)*p(d-h+K));let[n,k1]=norm(vr,K);return [u+rev(u),n,k1]}
let cases=0,counts=[],clocks=0;
for(let r of [2,3,4,5,7,11,19,31,50])for(let m of [2*r+4,3*r+9,4*r+17]){
let P=p(r),X=p(m),Y=10n*X,A=50n*P+6n,E=49n*P+5n;
let n=(X-1n)*(A*X-E),n1=n+rev(n),want=(Y-1n)*((P+1n)*Y+P-10n);
assert.equal(n1,want);assert.equal(n%(X-1n),0n);assert.notEqual(n%(Y-1n),0n);assert.equal(n1%(Y-1n),0n);assert.notEqual(n,rev(n));assert.notEqual(n1,rev(n1));let n2=n1+rev(n1),u=11n,v=110n,k=0,T=10n;
assert.equal(n2,value(u,v,k,P,Y,T));assert.notEqual(n2,rev(n2));
n=n2;let j=0;
while(P>p(k)*T*u&&P>v){
assert(j<4*r+20);let before=value(u,v,k,P,Y,T);assert.equal(n,before);assert.notEqual(n,rev(n));assert.equal((v%9n+9n)%9n,2n);
[u,v,k]=step(u,v,k,T);n+=rev(n);assert.equal(n,value(u,v,k,P,Y,T));assert.notEqual(n,rev(n));j++}
counts.push([r,m,j]);cases++;clocks+=2+j;
}
console.log(JSON.stringify({cases,clocks,counts}));
