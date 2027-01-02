'use strict';
const assert=require('node:assert/strict');
const A=[9,7,0,1,5,5,3,0,3,14,8,9,10,12,4,3,2,1,16,4,15,5,16,14,16];
const V=[2,4,2,13,3,14,2,13,2,1,10,6,8,9,10,0,1,4,11,13,13,13,9,1,10,4];
const A8=[2,10,10,17,5,2,11,7,16,17,9,4,18,9,0,10,9,11,5,11,15,4,17,10,9,9,4,8];
const W8=[10,14,9,9,8,1,14,3,7,13,7,9,8,18,9,0,14,9,1,2,11,7,16,13,1,8,8,16];
const rep=(a,n)=>Array.from({length:n},()=>a).flat();
const src=(u,k,v,j)=>A.concat(rep([9],u),[1,10],rep([8,10],k),[8,17,9],rep([9],v),V,rep([4,14,14,4],j));
function physical(q,c){
 const n=q.length,l=[0],h=Array(n+1),a=[],b=Array(n);
 for(let x of q){assert(x>=0&&x<=18);const s=x+l.at(-1);l.push(Math.floor(s/10));a.push(s%10)}
 const m=c===null?null:(c+l[n])%10;
 h[n]=c===null?l[n]:Math.floor((c+l[n])/10);
 for(let i=n-1;i>=0;i--){const s=q[i]+h[i+1];h[i]=Math.floor(s/10);b[i]=s%10}
 const g=h[0],r=q.map((_,i)=>a[i]+(g?(i?b[i-1]:1):b[i]));
 let c2;if(g){if(c===null)c2=2*b[n-1];else{r.push(m+b[n-1]);c2=null}}else c2=m===null?null:2*m;
 return{q:r,c:c2,g,ports:l.map((x,i)=>[x,h[i],g?(i?b[i-1]:1):0])};
}
function shape(n){let ds=String(n).split('').map(Number),m=Math.floor(ds.length/2);return {q:ds.slice(0,m).map((x,i)=>x+ds.at(-1-i)),c:ds.length%2?2*ds[m]:null}}
function literal(q){let a=q.map(x=>Math.min(9,x)),b=q.map((x,i)=>x-a[i]);assert(a[0]>0);return BigInt([...a,...b.reverse()].join(''))}
function path(q){
 let c=null,n=literal(q),rows=[];
 for(let t=0;t<5;t++){
  let s=String(n),rev=[...s].reverse().join('');assert.notEqual(s,rev);
  assert.deepEqual(shape(n),{q,c});assert(q.slice(0,25).some(x=>x%2));
  const e=physical(q,c);
  rows.push({q,c,g:e.g,ports:e.ports});q=e.q;c=e.c;n+=BigInt(rev);
 }
 assert.deepEqual(shape(n),{q,c});assert.notEqual(String(n),[...String(n)].reverse().join(''));
 rows.push({q,c});assert.deepEqual(rows.slice(0,5).map(r=>r.g),[0,1,1,1,0]);
 assert.deepEqual(rows.map(r=>r.c),[null,null,18,null,18,18]);return rows;
}
const base=path(src(6,3,6,3)),cuts=[28,35,44,78],periods=[1,2,1,4];
const tiles=cuts.map((p,i)=>base.map(r=>r.q.slice(p,p+periods[i])));
assert.deepEqual(tiles,[
 [[9],[9],[9],[9],[9],[9]],
 [[8,10],[18,0],[9,9],[9,9],[9,9],[9,9]],
 [[9],[9],[9],[9],[9],[9]],
 [[4,14,14,4],[9,9,9,9],[18,18,18,18],[18,18,18,18],[18,18,18,18],[18,18,18,18]]
]);
for(let p of cuts)assert(p<base[0].q.length);
for(let i=0;i<cuts.length;i++)for(let t=0;t<5;t++)assert.deepEqual(base[t].ports[cuts[i]],base[t].ports[cuts[i]+periods[i]]);
assert.deepEqual(base[5].q,A8.concat(rep([9],20),W8,rep([18],11)));
let checks=0;
for(let u of [0,1,3])for(let k of [0,1,3])for(let v of [0,1])for(let j of [0,1]){
 const rows=path(src(6+u,3+k,6+v,3+j)),counts=[u,k,v,j];
 for(let t=0;t<6;t++){
   let q=base[t].q.slice();for(let i=cuts.length-1;i>=0;i--)q.splice(cuts[i],0,...rep(tiles[i][t],counts[i]));
   assert.deepEqual(rows[t].q,q);assert.equal(rows[t].c,base[t].c);checks++;
 }
 assert.deepEqual(rows[5].q,A8.concat(rep([9],20+u+2*k+v),W8,rep([18],11+4*j)));
}
console.log(JSON.stringify({checks,cuts,periods,tiles,calendar:'01110',centers:base.map(r=>r.c),widths:base.map(r=>2*r.q.length+(r.c===null?0:1)),final9:20,final18:11,scope:'four-independent-parameter finite FGGGF bridge, not recurrence'}));
