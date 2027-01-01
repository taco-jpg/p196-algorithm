"use strict";
const assert=require("node:assert/strict");
const A=[1,3,7,7,3,1,9,5,9],B=[1,3,3,1,9,5,9,5,9];
const C=[...A.slice(0,8),9,7,9,5,9],D=[...B.slice(0,8),9,7,9,5,9];
const Z=[...A.slice(0,8),9,4,6,9,5,9],Z1=[...B.slice(0,8),9,4,6,9,5,9];
const repeat=(a,k)=>Array.from({length:k},()=>a).flat();
const P=[13,5,9,5,9,...repeat(A,3)],E=repeat(A,3);
const T=[repeat(A,3),repeat(B,3),[...C,...E],[...D,...E],[...Z,...E],[...Z1,...E]];
const G=[1,0,1,1,0,0,0,0,1,0,1,0,1,0,0,0,1,0],S=[9,3,20,2,0,0,3,3,31,0,4,0,37,3,3,0,4,0];
const fields=(g,s)=>s===(g?40:4)?[0,g,g?1:0,false]:g?[Math.floor(s/20),Math.floor(s/10)%2,s%10,true]:[Math.floor(s/2),s%2,0,true];
function edge(g,s,q,b){
 const [l,h,d,started]=fields(g,s);
 if(q<0||q>18||b<0||b>1||(!started&&!q)||Math.floor((q+b)/10)!==h)return null;
 const u=Math.floor((q+l)/10),x=(q+l)%10,y=(q+b)%10;
 return [g?20*u+10*b+y:2*u+b,x+(g?d:y)];
}
function walk(g,s,q,b){
 assert.equal(q.length,b.length);let out=[];
 for(let i=0;i<q.length;i++){const z=edge(g,s,q[i],b[i]);assert(z);s=z[0];out.push(z[1]);}
 return [s,out];
}
function finish(g,s,c){
 const [l,h,d,started]=fields(g,s);assert(started);
 if(c===null){assert.equal(l,h);return [[],g?2*d:null];}
 assert(c>=0&&c<=18&&c%2===0&&Math.floor((c+l)/10)===h);
 const digit=(c+l)%10;return g?[[digit+d],null]:[[],2*digit];
}
function mk(q,c){
 return BigInt(q.map(x=>Math.min(x,9)).join("")+(c===null?"":String(c/2))+q.map(x=>Math.max(x-9,0)).reverse().join(""));
}
const rev=n=>BigInt([...String(n)].reverse().join(""));
function fold(n){const ds=[...String(n)].map(Number),m=Math.floor(ds.length/2);return [ds.slice(0,m).map((x,i)=>x+ds[ds.length-1-i]),ds.length%2?2*ds[m]:null];}
function physical(n){
 const ds=[...String(n)].map(Number),L=ds.length,[q,c]=fold(n),carry=[0];
 for(let i=0;i<L;i++)carry.push(Math.floor((ds[i]+ds[L-1-i]+carry[i])/10));
 const g=carry[L],b=q.map((_,i)=>carry[L-1-i]);
 const [s,raw]=walk(g,g?40:4,q,b),[extra,c1]=finish(g,s,c),z=n+rev(n);
 assert.deepEqual(fold(z),[[...raw,...extra],c1]);assert.equal(String(z).length-L,g);
 return {z,g,q,c,b,raw,extra,c1};
}
const pieces=[P,...T,E],cuts=[0];for(const p of pieces)cuts.push(cuts.at(-1)+p.length);
let n=mk(pieces.flat(),0),rows=[pieces],centers=[0],checks=[],terminals=[];
for(let t=0;t<G.length;t++){
 const f=physical(n),g=G[t],s=S[t],current=rows.at(-1);assert.equal(f.g,g);assert.deepEqual(f.q,current.flat());assert.equal(f.c,centers.at(-1));
 const next=[],witness=[];
 for(let j=0;j<current.length;j++){
  const a=cuts[j],b=j===current.length-1?f.q.length:cuts[j+1],bs=f.b.slice(a,b),start=j===0?(g?40:4):s;
  const [stop,out]=walk(g,start,current[j],bs);
  assert.deepEqual(out,f.raw.slice(a,b));
  if(j<current.length-1){assert.equal(stop,s);next.push(out);}
  else{assert.deepEqual(finish(g,stop,f.c),[f.extra,f.c1]);next.push([...out,...f.extra]);terminals.push({g,stop,c:f.c,extra:f.extra,nextC:f.c1});}
  witness.push({g,start,stop,q:current[j],b:bs,out});
 }
 rows.push(next);centers.push(f.c1);checks.push(witness);n=f.z;
}
for(const row of rows)assert(row[0].some(x=>x%2)||[row[3],row[4],row[5],row[6]].every(w=>w.some(x=>x%2)));
assert.notDeepEqual(rows[3][1],rows[3][2]);assert.notDeepEqual(rows[3][3],rows[3][4]);assert.notDeepEqual(rows[3][5],rows[3][6]);
assert.deepEqual(rows[4][1],repeat([4],27));assert.deepEqual(rows[4][2],rows[4][1]);
assert.deepEqual(rows[4][3],[...repeat([4],9),8,7,7,8,...repeat([4],27)]);assert.deepEqual(rows[4][4],rows[4][3]);
assert.deepEqual(rows[4][5],[...repeat([4],9),12,0,6,9,6,...repeat([4],27)]);assert.deepEqual(rows[4][6],rows[4][5]);
let charge=14%9;
for(let t=4;t<=18;t++){const bg=rows[t][1][0];assert(rows[t][1].every(x=>x===bg));assert.equal(((rows[t][3].reduce((a,b)=>a+b,0)-40*bg)%9+9)%9,charge);assert.equal(((rows[t][5].reduce((a,b)=>a+b,0)-41*bg)%9+9)%9,(9-charge)%9);charge=charge*2%9;}
let cases=0;
function test(ids){let n=mk([...P,...ids.flatMap(i=>T[i]),...E],0);
 for(let t=0;t<=18;t++){const row=rows[t];assert.deepEqual(fold(n),[[...row[0],...ids.flatMap(i=>row[i+1]),...row.at(-1)],centers[t]]);assert.notEqual(n,rev(n));if(t<18){const z=n+rev(n);assert.equal(String(z).length-String(n).length,G[t]);n=z;}}
 cases++;
}
for(let k=1;k<=4;k++)for(let m=0;m<6**k;m++){let ids=Array.from({length:k},(_,i)=>Math.floor(m/6**i)%6);if(ids.some(i=>i>=2))test(ids);}
let rng=196;const random=()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng;};for(let i=0;i<40;i++){const ids=Array.from({length:5+random()%15},()=>random()%6);ids.push(2);test(ids);}
assert.equal(cases,1564);
console.log(JSON.stringify({result:"PASS exact compositional rows and terminals; all literal cases",cases,calendar:G,seams:S,centers,rows,checks,terminals}));
