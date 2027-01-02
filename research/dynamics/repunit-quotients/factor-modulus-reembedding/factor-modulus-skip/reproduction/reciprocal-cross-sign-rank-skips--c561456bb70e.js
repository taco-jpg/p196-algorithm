const assert=require('node:assert/strict'),R=n=>BigInt([...String(n)].reverse().join('')),F=n=>n+R(n);
const raw=n=>{let s=String(n),q=[];for(let i=0;i<s.length>>1;i++)q.push(+s[i]+ +s[s.length-1-i]);return[q,s.length%2?2*+s[s.length>>1]:null]};
const split=(q)=>{let a=Array(q.length);for(let i=0;i<Math.ceil(q.length/2);i++){let j=q.length-1-i;if(i===j){assert.equal(q[i]%2,0);a[i]=q[i]/2;continue}let x=Math.max(i===0?1:0,q[i]-9);a[i]=x;a[j]=q[i]-x;}return BigInt(a.join(''))};
const pattern=(p,k)=>Array.from({length:p},(_,i)=>i%k===0?9:(Math.floor(i/k)%2?0:18));
let count=0;
for(let k=2;k<=10;k++)for(let m=3;m<=7;m++){
 const B=10n**BigInt(k),p=2*m*k,Q=B**BigInt(2*m);
 let s=Array.from({length:m},(_,i)=>i===1?0:i%2?-1:1),ss=[...s,...s.slice().reverse().map(x=>-x)],D=ss.reduce((v,x)=>v*B+BigInt(Math.max(0,x))*(B-1n),0n),E=(B-1n)*(Q-1n)/(B+1n)+(B-1n)*(B**BigInt(2*m-2)-B);
 assert.equal(D-BigInt([...String(D)].reverse().join('')),E);
 let n=(D+1n)*(Q-1n),N=F(n),q=pattern(p,k),A=split(q.slice(0,p-k+1)),M=(B*Q+1n)*A,V=F(N);
 assert.equal(N,(Q-1n)*(Q+E+1n));assert.deepEqual(raw(N),[q,0]);assert.deepEqual(raw(M),[q,0]);assert.equal(F(M),V);
 assert.equal(V,(B*Q+1n)*11n*(Q-1n)/(B+1n));assert.deepEqual([String(n).length,String(N).length,String(V).length],[2*p,2*p+1,2*p+2]);for(let x of [n,N,M,V])assert.notEqual(x,R(x));count+=2;
}
for(let k=2;k<=10;k++)for(let m=1;m<=7;m++){
 if(k%2&&m%2)continue;const B=10n**BigInt(k),r=(2*m+1)*k,Q=B**BigInt(2*m+1),q0=Array.from({length:r},(_,i)=>Math.floor(i/k)%2?9:18),A=split(q0),E=(B**BigInt(2*m+2)-1n)/(B+1n)-1n,n=(Q+1n)*A,N=F(n),V=F(N),q=pattern(r,k),C=11n*(Q+1n)/(B+1n);
 assert.equal(A+R(A),Q+E);assert.equal(N,(Q+1n)*(Q+E));assert.deepEqual(raw(N),[q,18]);assert.equal(V,(B*Q-1n)*C);assert.deepEqual([String(n).length,String(N).length,String(V).length],[2*r,2*r+1,2*r+2]);for(let x of [n,N,V])assert.notEqual(x,R(x));count+=2;
}
console.log('PASS '+count+' literal true reciprocal sign-switch transitions, all full folds and safe rows.');
