'use strict';
const assert=require('node:assert/strict');
const rev=n=>BigInt([...String(n)].reverse().join(''));
const R=(n,k)=>BigInt([...String(n).padStart(k,'0')].reverse().join(''));
function seed(L,M){const q=[10,17,18,...Array(L).fill(0),1,2,2,...Array(M).fill(9)],a=q.map(x=>Math.max(0,x-9)),b=q.map((x,i)=>x-a[i]);return BigInt(a.join('')+'8438'+b.reverse().join(''))}
function row(n){let d=[...String(n)].map(Number),W=d.length,p=d.slice(0,Math.floor(W/2)).map((x,i)=>x+d[W-1-i]);let start=0,len=0;
 for(let j=0;j<p.length;){if(p[j]!==9){j++;continue}let k=j;while(k<p.length&&p[k]===9)k++;if(k-j>len){start=j;len=k-j}j=k;}
 const x=start-1,y=start+len,l=+(p[x]>9),C=d.slice(y,W-y),X=(l?C.map(v=>9-v):C).join('');
 let c=[0],q=d.map((x,i)=>x+d[W-1-i]);for(const v of q)c.push(Math.floor((v+c.at(-1))/10));
 assert.equal(c[y],l);assert.equal(c[W-y],1-l);
 assert.notEqual(p[x]>9,p[y]>9);assert.ok(len>0);
 return {W,y,l,X,k:W-2*y};
}
const cal='GFFFGFGFFFGFGFGF';
let table=[],g=0,odd=0,gf=0;
for(const [L,M] of [[40,40],[53,47]]){
 let n=seed(L,M),a=[];
 for(let t=0;t<=16;t++){a.push({n,...row(n)});assert.notEqual(n,rev(n));if(t<16){const next=n+rev(n);assert.equal(String(next).length-String(n).length,+(cal[t]==='G'));n=next;}}
 for(let t=0;t<=16;t++){
 let {n,W,y,l,X,k}=a[t],x=BigInt(X),Q=10n**BigInt(k);
 if(k%2){odd++;assert.equal(x%11n,10n);}
 if(t<16&&cal[t]==='G'){
 g++;let Y=a[t+1];assert.equal(Y.k,k+1);assert.equal(BigInt(Y.X)%11n,BigInt(k%2?1:10));
 let q=[...String(n)].reverse().map((v,i)=>+v+ +String(n)[i]),c=[0];for(let v of q)c.push(Math.floor((v+c.at(-1))/10));
 let D=BigInt(q.map((v,i)=>v-9*c[W-i]).reverse().join(''));
 let v=BigInt(String(D).padStart(W,'0').slice(y,W-y));if(l)v=Q-1n-v;
 let Z=x+R(x,k)-Q;assert.equal(11n*v,Z+10n*R(Z,k)+Q+1n);
 let S=11n*(Q-v)-1n;assert.equal(S,BigInt(Y.X)+R(BigInt(Y.X),k+1)-10n*Q);
 assert.equal(S%11n,10n); assert.equal((11n*Q-1n-S)/11n,v);
 if(cal[t+1]==='F'){
 let T=a[t+2].X; let s=String(S).padStart(k+1,'0'),r=0;while(s.length>1&&+s[0]+ +s.at(-1)===9){s=s.slice(1,-1);r++;}
 let ss=BigInt(s),flip=+(+s[0]+ +s.at(-1)<9);if(flip)ss=10n**BigInt(s.length)-1n-ss;
 assert.equal(String(ss).padStart(s.length,'0'),T);assert.equal(a[t+2].y-y,r);
 gf++;if(L===40)table.push([t,X,String(v),String(S).padStart(k+1,'0'),r,flip,T]);}
 }
 }
}
assert.deepEqual(table,[[0,'8438','7777','24452',0,1,'75547'],[4,'978','858','1561',0,1,'8438'],[6,'8438','7777','24452',0,1,'75547'],[10,'978','858','1561',0,1,'8438'],[12,'8438','7777','24452',0,1,'75547'],[14,'75547','50105','548844',1,1,'5115']]);
console.log('PASS',g,'G residues,',odd,'odd residues,',gf,'actual GF center adapters (no later chronology)');
