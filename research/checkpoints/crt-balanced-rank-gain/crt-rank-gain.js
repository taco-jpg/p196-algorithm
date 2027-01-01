'use strict';
const assert=require('node:assert/strict');
const mod=(x,m)=>((x%m)+m)%m;
const gcd=(a,b)=>b?gcd(b,a%b):a;
function build(A,B,r){
 assert(A>=3&&A<B&&A%2===1&&B%2===1&&r>=1&&r%2===1&&gcd(A,B)===1);
 const N=2*A*B,mid=A*B,s=mid-(B-1)/2,ref=i=>N-1-i;
 const cl=i=>Math.min(mod(i,A),mod(ref(i),A));
 const pos=Array.from({length:(B-1)/2},(_,i)=>[s+i,ref(s+i)]),forced=[s-2,s+B],classes=pos.map(p=>cl(p[0]));
 let k=classes.indexOf(cl(forced[0]));assert(k>=0);classes.splice(k,1);
 const neg=[forced];
 for(let i=1;i<pos.length;i++){
  const q=mod(pos[i][0],B);let v=classes.shift();
  if(q===0&&v===0)v=A-1;if(q===B-1&&v===A-1)v=0;
  let x=q;while(x<mid&&mod(x,A)!==v)x+=B;assert(x<mid);
  if(x>=s&&x<s+B-1)x+=mid;
  const y=ref(x);assert(x!==0&&y!==0&&x!==N-1&&y!==N-1);
  neg.push([x,y]);
 }
 assert.equal(classes.length,0);
 const used=new Set;for(let i of [...pos.flat(),...neg.flat()]){assert(!used.has(i));used.add(i)}
 for(let i of neg.flat())assert(i<s||i>=s+B);
 const buckets=new Map;for(let n of neg){let c=cl(n[0]);if(!buckets.has(c))buckets.set(c,[]);buckets.get(c).push(n)}
 const x=Array.from({length:N},(_,i)=>i<mid?4:5);
 for(let p of pos){
  const n=buckets.get(cl(p[0])).pop(),q=mod(p[0],A),i=n.find(j=>mod(j,A)===q);assert(i!==undefined);x[p[0]]++;x[i]--;
 }
 assert(x.every(d=>d>=3&&d<=6));
 const n=BigInt(x.slice().reverse().map(d=>String(d).repeat(r)).join(''));
 return {n,s,x,pos,neg};
}
const R=n=>BigInt([...String(n)].reverse().join(''));
function physical(n){
 const ds=[...String(n)].reverse().map(Number);let c=0;const carries=[],out=[];
 for(let i=0;i<ds.length;i++){let z=ds[i]+ds.at(-i-1)+c;out.push(z%10);c=Math.floor(z/10);if(c)carries.push(i+1)}
 if(c)out.push(c);const v=BigInt(out.reverse().join(''));assert.equal(v,n+R(n));return {v,carries,g:c};
}
const seq=(a,b)=>Array.from({length:Math.max(0,b-a+1)},(_,i)=>a+i);
function mass(n,r,m){
 let S=Array(r).fill(0),ds=[...String(n)].reverse().map(Number);for(let i=0;i<ds.length;i++)S[i%r]+=ds[i];
 assert(S.every(x=>x===9*m));assert.equal(n%(10n**BigInt(r)-1n),0n);
}
let cases=0;
for(let [A,B]of [[3,5],[3,7],[5,7],[5,9],[7,9],[7,11],[9,11],[11,13],[3,11],[5,13]])for(let r of [1,3,5]){
 let {n,s,x}=build(A,B,r),L=2*A*B*r,a=s*r,b=a+B*r,T=B*r;
 mass(n,A*r,B);assert.equal(String(n).length,L);
 const expect=[seq(a+1,b),[...seq(1,a),...seq(b+1,L)],[...seq(2,a-r),a+1,...seq(b-r+1,b),...seq(b+2,L+1)],[1,...seq(3,a+(r===1?1:0)),...seq(b+(r===1?2:1),L),L+2]];
 const gs=[];
 for(let t=0;t<4;t++){
  let z=physical(n);assert.notEqual(n,R(n));assert.notEqual(z.v,R(z.v));assert.deepEqual(z.carries,expect[t]);
  mass(z.v,T,2*A-1);gs.push(z.g);n=z.v;assert.equal(String(n).length,L+t);
 }
 assert.deepEqual(gs,[0,1,1,1]);cases++;
}
console.log(JSON.stringify({cases,calendar:'FGGG',rankChange:'Ar to Br',massChange:'B to 2A-1',scope:'all odd coprime3<=A<B, odd r; exact general CRT gain followed by three retained balanced growths, not recurrence'}));
