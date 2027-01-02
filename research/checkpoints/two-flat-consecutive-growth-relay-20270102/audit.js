'use strict';
function certificate(){
const assert=(b,m="assertion failed")=>{if(!b)throw Error(m)}, eq=(a,b)=>assert(JSON.stringify(a)===JSON.stringify(b),JSON.stringify([a,b]));
const P=[9,10,6,7,4,9,17,1,2,2,18,18,18,9,1,6,3,9,9,1,5,2,6,8,5,8,8,4];
const p=[2,7,11,6,5,17,3,10,5,2,9,9,9,12,4,16,5,2,2,5,6,0,6,11,15,16,6,5],c=[15,1,9,10,5,0,15,0,0,10,17,11,11,16,14,15,10,6,12,2,6,0,16,9,10,5,6,16,6,5,7,7,1,3,7,6,16,9,10,4,9,5],t=[15,9,3,15,4,15,14,5,0,5,15,11];
const cal="FFGGFFFFG",lo=s=>Math.floor(s/20),hi=s=>Math.floor(s/10)%2,z=s=>s%10,key=s=>s.join(",");
const init=[...cal].map(x=>x==="G"?11:0), U=[10,30,4,22,20,10,10,10,26], V=[20,10,8,32,10,20,30,20,7];
function moves(s,x,g){let a=[];for(let H=0;H<=1;H++)if(Math.floor((x+H)/10)===hi(s)){const d=(x+lo(s))%10,e=(x+H)%10;a.push([20*Math.floor((x+lo(s))/10)+10*H+(g?e:0),[g?z(s):e,d]]);}return a;}
function invword(S,w,g,head=false){for(let i=0;i<w.length;i++){const B=new Set();for(const u of S)for(let x=Number(head&&i===0);x<=18;x++)for(const [v,pair] of moves(u,x,g))if(pair[0]+pair[1]===w[i])B.add(v);S=[...B].sort((a,b)=>a-b);}return S;}
function edges(s,start,x,y,emit){const v=s.slice(),pairs=[];function go(i,x){if(i===cal.length){if(x===y)emit(v.slice(),pairs.slice());return;}for(const [u,a] of moves(s[i],x,cal[i]==="G")){v[i]=u;pairs[i]=a;go(i+1,a[0]+a[1]);}}go(start,x);}
function walk(s,w,offset,to){let A=new Map([[key(s),{s,h:[]}]]);for(let i=0;i<w.length;i++){let B=new Map();for(const o of A.values())edges(o.s,0,w[i],[8,10,4][offset+i]??9,(v,pair)=>B.set(key(v),{s:v,h:o.h.concat([pair])}));A=B;}assert(A.has(key(to)),"missing path");return A.get(key(to)).h;}
for(const g of [false,true])eq(invword([g?11:0],P.slice(0,11),g,true),[]);
const h=walk(init,p,0,U);walk(U,c,p.length,U);walk(U,t,p.length,V);
const mismatch=Array.from({length:cal.length},(_,i)=>h.findIndex(a=>a[i][0]!==a[i][1]));eq(mismatch,[1,0,0,0,2,1,1,0,0]);
// Exact odd centers of initial F,F; extra pair of odd-to-even G.
let d=3;for(let i=0;i<2;i++){let a=2*d+lo(V[i]);eq(Math.floor(a/10),hi(V[i]));d=a%10;}eq(d,4);
let a=2*d+lo(V[2]);eq(Math.floor(a/10),hi(V[2]));let extra=z(V[2])+a%10;eq(extra,16);
let joins=[];edges(V,3,extra,9,(v)=>{if(lo(v[3])!==hi(v[3]))return;let d=z(v[3]);let centers=[d];for(let i=4;i<8;i++){let a=2*d+lo(v[i]);if(Math.floor(a/10)!==hi(v[i]))return;d=a%10;centers.push(d);}let a=2*d+lo(v[8]);if(Math.floor(a/10)===hi(v[8])&&z(v[8])+a%10===9)joins.push({v,centers});});assert(joins.length>0);eq(joins[0].centers,[7,4,9,9,8]);
// Complete inverse obstruction for every j>=1, including both width cases.
const S=invword([0],p,false,true);eq(S,[0,20]);eq(invword(S,c,false),[]);eq(invword([11],p,true,true),[]);eq(invword(S,t,false),[20]);
// j=0 is an exception: F center 1 gives 2*1+1=3 with outgoing zero.
eq(lo(20),1);eq(hi(20),0);
const alt=w=>w.reduce((a,x,i)=>a+(i%2?-x:x),0);eq(alt(p)+alt(t)+3,-36);eq(alt(c),62);
let clocks=0;for(let j=0;j<=80;j++){const q=p.concat(...Array.from({length:j},()=>c),t);let n=q.map(x=>Math.min(9,x)).join("")+3+q.slice().reverse().map(x=>Math.max(0,x-9)).join("");eq(BigInt(n)%11n===0n,j%11===2);for(let i=0;i<=10;i++){eq([...n].findIndex((x,k)=>x!==n[n.length-1-k]),[0,...mismatch,0][i]);if(i===9)eq([...n.slice(0,n.length/2)].map((x,k)=>+x+ +n[n.length-1-k]),[8,10,4,...Array(39+42*j).fill(9)]);if(i<10){let v=(BigInt(n)+BigInt([...n].reverse().join(""))).toString();eq(v.length-n.length,Number((cal+"F")[i]==="G"));n=v;clocks++;}}eq(n,"904"+"9".repeat(2*(39+42*j))+"508");}
return {U,V,mismatch,joins,clocks,rank:"39+42j",divisible11Rank:"123+462k",inverseF:S,inverseFafterLoop:[],inverseG:[],exception:"j=0"};
}
console.log(JSON.stringify(certificate()));
