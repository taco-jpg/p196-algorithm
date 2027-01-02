"use strict";const assert=require("node:assert/strict");
let residue=0,rules=0,accepted=0,period=0;
const mod=(x,k)=>((x%k)+k)%k;
for(let a=1;a<5;a++)for(let b=0;b<5;b++){let pow=1,found=false;for(let t=0;t<20;t++){if(mod(pow*a,5)===2&&mod(pow*(b+t*a),5)===2)found=true;pow=mod(2*pow,5)}assert(found);residue++}
function markers(parts,a){
 let p=[],sg=1;for(let n=0;n<parts.length;n++){for(let i=0;i<parts[n];i++){p.push(sg*a);sg=-sg}a=3-a}
 let out=[];for(let i=0;i<=p.length;i++){let r=(p[i]||0)+(p[i-1]||0);if(r){let s=Math.sign(r),f=Math.abs(r)===2;out.push({i,s,t:f?-s:s,mag:3-Math.abs(r)})}}
 return out;
}
for(let M=0;M<=3;M++)for(let a of [1,2]){
 function loop(parts){if(parts.length<M+1){for(let n of [1,2,3,4])loop(parts.concat(n));return}
 const out=markers(parts,a);let good=true;for(let i=1;i<out.length;i++){if(out[i].t===out[i-1].t)good=false;if(out[i].s===out[i-1].s&&out[i].i!==out[i-1].i+1)good=false;if(i>=2&&out[i].s===out[i-2].s)good=false}
 const expect=M===0?parts[0]%2===0:M===1?(a===2?parts[0]===1&&parts[1]%2===1:parts[1]===1&&parts[0]%2===1):M===2?a===2&&parts[0]===1&&parts[2]===1&&parts[1]%2===0:false;
 assert.equal(good,expect);rules++;if(good)accepted++;
 }loop([])
}
function carries(q){let n=q.length,j=q.findIndex(v=>v!==9);assert(j>=0);let l=[],h=[],c=+(q[j]>=10);for(let k=1;k<=n;k++){let i=(j+k)%n;l[i]=c;c=+(q[i]+c>=10)}c=+(q[j]>=10);for(let k=1;k<=n;k++){let i=mod(j-k,n);h[(i+1)%n]=c;c=+(q[i]+c>=10)}return {l,h}}
let t=[4,-2,2,-4,0],base=t.slice();
for(let k=0;k<10;k++){
 let q=t.map(x=>9+2*(x===0?0:x-5*Math.sign(x))),{l,h}=carries(q);
 for(let i=0;i<5;i++)assert.equal(l[i]+h[i],1);
 let r=q.map((x,i)=>x+l[i]-10*l[(i+1)%5]+q[mod(i-1,5)]+h[i]-10*h[mod(i-1,5)]);
 assert.deepEqual(r,t.map((x,i)=>9+2*(x+t[mod(i-1,5)])));
 let p=carries(r);for(let i=0;i<5;i++)assert.equal(p.l[i]+p.h[(i+1)%5],1);
 let v=r.map((x,i)=>2*x+p.l[i]+p.h[(i+1)%5]-10*(p.l[(i+1)%5]+p.h[i]));
 let t2=v.map(y=>{let x=(y-9)/2;return x-5*Math.sign(x)});
 assert.deepEqual(t2,t.map((_,i)=>-t[(i+2)%5]));t=t2;period++;
}
assert.deepEqual(t,base);
console.log(JSON.stringify({residue,rules,accepted,period,status:"PASS"}));