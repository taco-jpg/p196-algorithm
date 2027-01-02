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

const H=[4,13,9,10,2,2,11,9,11,6,14,9,4,16,1,11,10,10,7,12,7,2,18,6,17];
const T=[10,10,5,16,2,10,18,6,18,15,16,8,0,12,6,14];
function shape(n){const d=String(n).split('').map(Number),m=Math.floor(d.length/2);return {q:d.slice(0,m).map((x,i)=>x+d.at(-1-i)),c:d.length%2?2*d[m]:null}}
function literal(q,c){let a=q.map(x=>Math.min(9,x)),b=q.map((x,i)=>x-a[i]);assert(a[0]>0);return BigInt([...a,...(c===null?[]:[c/2]),...b.reverse()].join(''))}
function path(q,c,nstep){let n=literal(q,c),rows=[];for(let t=0;t<=nstep;t++){const s=String(n),rev=[...s].reverse().join('');assert.notEqual(s,rev);assert.deepEqual(shape(n),{q,c});assert(q.slice(0,28).some(x=>x%2));const e=physical(q,c);rows.push({q,c,g:e.g,ports:e.ports});q=e.q;c=e.c;n+=BigInt(rev)}return rows}

const eq=(x,y)=>x.join()===y.join(),starts=(q,i,p)=>eq(q.slice(i,i+p.length),p);
function target(q,c){
 if(c!==18||!starts(q,0,A8))return null;
 let p=A8.length,j=p;while(q[j]===9)j++;
 if(!starts(q,j,W8))return null;let k=j+W8.length;
 if(!q.slice(k).every(x=>x===18))return null;
 return {N:j-p,M:q.length-k};
}
function source(q,c){
 if(c!==null||!starts(q,0,A))return null;
 let p=A.length,j=p;while(q[j]===9)j++;let u=j-p-6;
 if(u<0||q[j]!==1||q[j+1]!==10)return null;j+=2;
 let k=0;while(q[j]===8&&q[j+1]===10){k++;j+=2}
 if(k<3||!starts(q,j,[8,17,9]))return null;j+=3;
 let l=j;while(q[l]===9)l++;let v=l-j-6;
 if(v<0||!starts(q,l,V))return null;l+=V.length;
 let m=0;while(starts(q,l,[4,14,14,4])){m++;l+=4}
 if(m<3||l!==q.length)return null;return {u,k:k-3,v,j:m-3};
}
const L=67;
let q=H.concat(rep([18],L),T),c=null,n=literal(q,c),l=25,r=l+L,status=null,events=[];
for(let t=0;t<4096;t++){
 const S=String(n),rev=[...S].reverse().join('');
 assert.notEqual(S,rev);assert.deepEqual(shape(n),{q,c});
 const hitA=target(q,c),hitB=source(q,c);assert.equal(hitA,null);assert.equal(hitB,null);
 if(r-l<=2){status={t,len:r-l,l,r,c,q,width:S.length};break}
 const e=physical(q,c);let nl=l+1,nr=r-1;
 assert(e.q.slice(nl,nr).every(x=>x===18));
 while(nl>0&&e.q[nl-1]===18)nl--;
 while(nr<e.q.length&&e.q[nr]===18)nr++;
 events.push([t+1,e.g,nl,nr,e.c]);
 q=e.q;c=e.c;n+=BigInt(rev);l=nl;r=nr;
}
assert(status);assert.deepEqual([status.t,status.len,status.l,status.r,status.c,status.width],[104,2,77,79,4,255]);
console.log(JSON.stringify({status,events,scope:'L67 only, first inherited high run length<=2; exact no match to specified source/target before or at event'}));
