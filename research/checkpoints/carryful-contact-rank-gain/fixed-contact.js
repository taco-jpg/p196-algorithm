const assert=require('node:assert/strict');
const p=x=>10n**BigInt(x),rev=n=>BigInt([...String(n)].reverse().join(''));
function padRev(n,d){return BigInt([...String(n).padStart(d,'0')].reverse().join(''))}
function borrowAdd(x,y,d){let b=0,B=0n;for(let i=0;i<d;i++){let n=Number(x%10n)+Number(y%10n)+b;b=Number(n>=10);x/=10n;y/=10n;if(i<d-1)B=10n*B+BigInt(b)}assert.equal(b,0);return B}
let cases=0;
for(let V=0n;V<=8n;V++){let A=5006n,E=4905n+10n*V,AA=A+padRev(E,4),EE=E+padRev(A-1n,4)-10000n,C=borrowAdd(A-1n,E,4);
assert.equal(C,100n);assert.equal(AA,100n*(101n+V));assert.equal(EE,-90n+10n*V);assert.equal(AA,10n*EE+110n*C);
for(let m of [5,6,7,12,30,100,401]){let X=p(m),n=(X-1n)*(A*X-E),f=n+rev(n),target=(10n*X-1n)*((101n+V)*10n*X+90n-10n*V);
assert.equal(f,target);assert.equal(n%(X-1n),0n);assert.notEqual(n%(10n*X-1n),0n);assert.equal(f%(10n*X-1n),0n);assert.notEqual(f,rev(f));assert.notEqual(n,rev(n));cases++}}
function normalize(c,k){while(k&&c.every(x=>x%10n===0n)){c=c.map(x=>x/10n);k--}return {c,k}}
function step(state){let {c,k}=state,[A,a,E]=c,d=(A-BigInt(a<0n)).toString().length;function R(x,b){let q=+(x<0n),v=x-BigInt(b),h=(v<0n?-v:v)-BigInt(q),j=h.toString().length,e=Math.max(0,j-d),r=BigInt(q-b)*p(d+e)+BigInt(1-2*q)*rev(h)*p(d-j+e);return [r,e]}let rr=[R(E,0),R(a,+(E<0n),d),R(A,+(a<0n))],K=Math.max(k,...rr.map(x=>x[1])),C=c.map((x,i)=>x*p(K-k)+rr[i][0]*p(K-rr[i][1]));return normalize(C,K)}
function wd({c,k}){return (c[0]-BigInt(c[1]<0n)).toString().length-k}
function value(q,Y){let [A,a,E]=q.c,s=A*Y*Y+a*Y+E;assert.equal(s%p(q.k),0n);return s/p(q.k)}
let checked=0,hit=[],counts=[];
for(let V=0n;V<=8n;V++){let q={c:[101n+V,-11n*(V+1n),-90n+10n*V],k:0},d0=wd(q),Y=p(40),n=value(q,Y),j=0;
while(wd(q)<d0+2){assert(j<13);q=step(q);n+=rev(n);assert.equal(n,value(q,Y));assert.notEqual(n,rev(n));let[A,a,E]=q.c;for(let r=0;r<=2;r++)for(let sign of [-1n,1n]){let z=p(r);if(A+sign*z*a+z*z*E===0n&&A%(z*z*p(q.k))===0n&&E%p(q.k)===0n)hit.push([V.toString(),j+1,r,sign.toString()])}checked++;j++}counts.push(j)}
assert.deepEqual(hit,[]);
console.log(JSON.stringify({rankGainCases:cases,continuationClocks:checked,counts,hit}));
