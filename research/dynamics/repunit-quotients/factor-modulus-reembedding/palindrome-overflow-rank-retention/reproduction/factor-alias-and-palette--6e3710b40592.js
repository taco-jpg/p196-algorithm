'use strict';
const assert=require('node:assert/strict');
const rng=q=>Array.from({length:Math.min(9,q)-Math.max(0,q-9)+1},(_,i)=>Math.max(0,q-9)+i);
const R=n=>BigInt([...String(n)].reverse().join(''));
const event=p=>p===1?'183194665388367539247':'18319'+'8'.repeat(p-1)+'4665391'+'2'.repeat(p-3)+'1936753'+'8'.repeat(p-1)+'9247';
function edges(s,H,head=false){
 const [l,h]=s.split(',').map(Number),[u,v,w]=H,E=[];
 for(let x of rng(u))for(let y of rng(v)){if(head&&!y)continue;for(let z of rng(w)){
  const a=4*x+2*z+v-y,b=4*y+2*(w-z)+u-x;
  if((a+l)%10)continue;const ln=(a+l)/10,hn=10*h-b;
  if(ln>=0&&ln<=7&&hn>=0&&hn<=7)E.push({from:s,to:[ln,hn].join(','),x,y,z,H});
 }}
 return E;
}
const caps=[[13,8,12],[9,12,8],[11,5,12],[16,10,10],[16,17,3]],bulk=[16,16,4];
const init=()=>new Set(Array.from({length:7},(_,i)=>[2*(i+1),i+1].join(',')));
const step=(A,H,head=false)=>new Set([...A].flatMap(s=>edges(s,H,head).map(e=>e.to)));
const term=(s,H,z)=>{let[l,h]=s.split(',').map(Number);return rng(H).filter(x=>3*x+H+2*z+l===10*h)};
let A=init(),counts=[A.size];for(let i=0;i<caps.length;i++){A=step(A,caps[i],i===0);counts.push(A.size)}
assert.deepEqual(counts,[7,24,43,35,23,5]);
const all=Array.from({length:64},(_,i)=>[i>>3,i%8].join(',')),E=all.flatMap(s=>edges(s,bulk));
let reach=new Set(A),back=new Set(all.filter(s=>term(s,16,2).length));
for(;;){let r=new Set([...reach,...E.filter(e=>reach.has(e.from)).map(e=>e.to)]);if(r.size===reach.size)break;reach=r}
for(;;){let r=new Set([...back,...E.filter(e=>back.has(e.to)).map(e=>e.from)]);if(r.size===back.size)break;back=r}
assert.equal([...reach].filter(s=>back.has(s)).length,0);assert.equal(E.length,28);
let sizes=[];while(A.size){assert(![...A].some(s=>term(s,16,2).length));sizes.push(A.size);A=step(A,bulk)}
assert.deepEqual(sizes,[5,6,2]);
function shapes(p){
 const s=event(p),m=p+6,ad=[...s.slice(0,m)].reverse().map(Number),bd=[...s.slice(m,2*m)].reverse().map(Number),cd=[...s.slice(2*m)].reverse().map(Number);
 const H=[];for(let r=0;r<(m-1)/2;r++){let j=m-1-r;H.push([ad[r]+cd[j],ad[j]+cd[r],bd[r]+bd[j]])}
 const j=(m-1)/2;return {s,H,cen:[ad[j]+cd[j],bd[j]]};
}
for(let p of [5,7,11]){
 let z=shapes(p);assert.deepEqual(z.H,caps.concat(Array((p-5)/2).fill(bulk)));assert.deepEqual(z.cen,[16,2])
}
const small=[];
for(let p of [1,3]){
 const z=shapes(p);let A=init(),counts=[];
 for(let i=0;i<z.H.length;i++){A=step(A,z.H[i],i===0);counts.push(A.size)}
 const ends=[...A].filter(s=>term(s,...z.cen).length);
 small.push({p,counts,ends:ends.length});assert.equal(ends.length,p===1?3:1);
}
function folded(n){let d=[...String(n)].map(Number);return [d.slice(0,d.length>>1).map((x,i)=>x+d.at(-i-1)),d[d.length>>1]]}
for(let [p,s] of [[1,'275731655388377893056'],[1,'290383653685577647536'],[1,'292693653289577634336'],[3,'685297304629911366998988042']]){
 let n=BigInt(s),o=BigInt(event(p)),Y=10n**BigInt(p+6);
 assert.equal(n%(Y-2n),0n);assert.deepEqual(folded(n),folded(o));assert.equal(n+R(n),o+R(o))
}
// One sixth palette clock. Generic affine-run proof: split by affine
// lengths whose order and positivity hold for every odd p>=7.
const add=(x,y)=>[x[0]+y[0],x[1]+y[1]],sub=(x,y)=>[x[0]-y[0],x[1]-y[1]];
function sign(x){if(!x[0])return Math.sign(x[1]);assert.equal(Math.sign(7*x[0]+x[1]),Math.sign(x[0]));return Math.sign(x[0])}
function app(L,d,len){if(!len[0]&&!len[1])return;assert(sign(len)>0);if(L.length&&L.at(-1)[0]===d)L.at(-1)[1]=add(L.at(-1)[1],len);else L.push([d,len])}
function con(L,s){for(let d of s)app(L,+d,[0,1])}
let q=[];con(q,'18319');app(q,8,[1,-1]);con(q,'4665391');app(q,2,[1,-3]);con(q,'1936753');app(q,8,[1,-1]);con(q,'9247');
const A1=q.slice().reverse().map(([d,L])=>[d,L.slice()]),B1=q.map(([d,L])=>[d,L.slice()]);let i=0,j=0,c=0,out=[];
while(i<A1.length&&j<B1.length){
 const a=A1[i],b=B1[j],z=sign(sub(a[1],b[1])),len=z<=0?a[1]:b[1];
 let v=a[0]+b[0]+c;app(out,v%10,[0,1]);c=Math.floor(v/10);
 const rem=sub(len,[0,1]);if(rem[0]||rem[1]){assert(sign(rem)>0);v=a[0]+b[0]+c;app(out,v%10,rem);c=Math.floor(v/10)}
 if(z<=0)i++;else a[1]=sub(a[1],len);
 if(z>=0)j++;else b[1]=sub(b[1],len);
}
assert.equal(i,A1.length);assert.equal(j,B1.length);assert.equal(c,0);out.reverse();
let exp=[];con(exp,'92618');app(exp,7,[1,-2]);con(exp,'20429303');app(exp,4,[1,-3]);con(exp,'1293402');app(exp,7,[1,-2]);con(exp,'80628');assert.deepEqual(out,exp);
for(let p of [7,9,17]){
 let n=BigInt(event(p));assert.equal(String(n+R(n)),out.map(([d,[a,b]])=>String(d).repeat(a*p+b)).join(''));
}
const smallSixth=[1,3,5].map(p=>{let n=BigInt(event(p));return {p,n:String(n+R(n)),g:String(n+R(n)).length-String(n).length}});
console.log(JSON.stringify({counts,bulkSizes:sizes,bulkLive:0,small,smallSixth,paletteReturn:[7,4,7],stockDeltas:[-4,-3,-4],guardDelta:13,scope:'Y-2 aliases cofinal none,4 literal finite witnesses; one six-clock palette macro depletion'}));
