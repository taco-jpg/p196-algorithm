#!/usr/bin/env node
/*
Exact cross-family nested-timer genealogy, 2027-01-01.
Run: node nested-five-pump-genealogy.js nested-timer.lean five-pump.json
Input Git blobs (not commits):
  b7d266d549705babb7e0b93c205cbf1e2b737da2 (NestedIndependentTimer.lean)
  8d896e79fdba3fc6c69488ad633718468e7618b6 (five-pump packet)
Paper proof with exact executable checks; no local Lean/kernel replay.

Let N(a,b,c,d,e,f,g,h) denote the existing nested timer shape at row 0,
with physical stock lengths in order 9,18,9,0,9,18,9,0 and doubled center 0.
The fixed caps are the original NestedIndependentTimer A,W,R,C repeated.
The row-0 base stocks are all 14, row-12 stocks are
(17,11,17,11,17,11,17,13), and row-24 stocks are (20,8,20,8,20,8,20,11).
Every listed interval consists of identical full-port self-loop columns
throughout the designated path (including next-row symbol).
An interval of length m permits any signed change >= -m: repeat the first
column for positive changes, erase initial columns for negative changes.
The adjacent state is unchanged; genuine head, terminal and growth remain.
Because cuts are physical and disjoint and no terminal-extra cell is
edited, this is a proof for ALL integer changes satisfying these bounds,
not a finite parameter extrapolation. Odd pair sums in the fixed prefix
(<51) certify nonpalindromicity uniformly.

New result 1: N(16+x1,2,14+x2,48+x3,16+x4,2,14+x5,1)
has a true seven-clock prefix to the long-packet row 0, as folded words.
The edits remove 12+12+13 loop columns and insert 2+34+2, net +1.
The five independent cuts lie in the same corresponding runs at the
splice; no equality of numerical realizations at the folded splice is
assumed. The original numerical step is determined by the complete
folded word (including true center): each decimal column sum is fixed.
Thus the original long path follows, and its final folded equality
with the short path yields actual equal integers one clock later.
For any realization S of short row 0 with five pumps and any realization
T of the above N shape,
    R^149(T)=R^4(S), width(S)-width(T)=36,
    FirstHit(S,h) -> FirstHit(T,h+145).
Safety at times 0..148 and 0..3 is certified by fixed odd pair sums.

New result 2: split the existing 24-clock path into two independent
12-clock paths and change the same stock lengths, using distinct
physical cut intervals on each half. The common allowable removal
counts are (14,7,14,7,14,7,14,10), so all target stock vectors
z >= (6,1,6,1,6,1,6,1) admit a predecessor
    z' = z+(-6,6,-6,6,-6,6,-6,3).
Their common midpoint is an exact folded word (same eight stock
lengths, fixed caps, center). Their common final shape is N(z).
All initial stocks remain nonnegative; zero-length nine stocks are
allowed because deleting an entire self-loop interval retains its
boundary state. The earlier root has physical width smaller by 6.
For any realizations n' of N(z') and n of N(z),
    R^25(n')=R(n), FirstHit(n,h)->FirstHit(n',h+24).
The extra step is indispensable for numerical equality; n has an odd
pair sum, so any first hit is >=1. The two 12-clock paths compose
through the actual iterates, not an arbitrary inner history.

Consequently let X=sum xi and
K=floor(min(16+x1,14+x2,16+x4,14+x5)/6).
For every 0<=k<=K there is a positive actual N-root T_k with
    width(T_k)=1075+2X-6k,
    R^(149+24k)(T_k)=R^4(S),
    FirstHit(S,h)->FirstHit(T_k,h+145+24k).
This is a recursively compositional cross-family selector on its
interior, with precise finite union of four boundary types (one of the
four nine stocks <6), but the boundary is NOT a bounded set of roots.
For k large, X>=24k-60, so width(T_k)>=955+42k. This proves that this
selector alone cannot provide a finite-root compactness argument.
The missing step is a new genealogy across the small-nine boundary
with positive time gain and a further well-founded width reduction.
No decimal Lychrel witness, no all-time closure, no Lean claim.
*/
"use strict";
const fs=require("fs");
const src=fs.readFileSync(process.argv[2],"utf8");
const P=JSON.parse(fs.readFileSync(process.argv[3],"utf8"));
const rows=[...src.matchAll(/⟨\s*"([0-9:;<=>?@AB]+)"\s*,\s*(none|some \d+)\s*,\s*"([^"]+)"\s*,\s*(\d+)\s*⟩/g)].map(m=>({q:[...m[1]].map(x=>x.charCodeAt(0)-48),c:m[2]==="none"?null:+m[2].slice(5),p:[...m[3]].map(x=>x.charCodeAt(0)-48),g:+m[4]}));
const I0=[[53,66],[123,132],[187,200],[257,266],[321,334],[391,400],[455,468],[525,535]];
const I1=[[53,69],[126,132],[187,203],[260,266],[321,337],[394,400],[455,471],[528,537]];
const IT=[[53,66],[121,132],[187,200],[255,266],[321,334],[389,400],[455,468],[523,535]];
const target0=[16,2,14,48,16,2,14,1],base24=[20,8,20,8,20,8,20,11];
const cuts=[60,129,194,263,328,397,462,532];
function A(b,m){if(!b)throw Error(m)}
function eq(a,b){return a.c===b.c&&a.q.length===b.q.length&&a.q.every((x,i)=>x===b.q[i])}
function V(rs){
 for(let t=0;t<rs.length-1;t++){
  let a=rs[t],b=rs[t+1],n=a.q.length;
  A(a.q[0]>0&&a.p.length===n+1&&a.p[0]===11*a.g,"head");
  for(let i=0;i<n;i++){
   let q=a.q[i],s=a.p[i],r=a.p[i+1],l=s/20|0,h=s/10%2|0,H=r/10%2|0,d=s%10,x=(q+l)%10,y=(q+H)%10;
   A(q>=0&&q<=18&&((q+H)/10|0)===h&&r===20*((q+l)/10|0)+10*H+(a.g?y:0)&&b.q[i]===x+(a.g?d:y),"cell "+t+" "+i);
  }
  let s=a.p[n],l=s/20|0,h=s/10%2|0,d=s%10;
  if(a.c===null)A(l===h&&b.q.length===n&&b.c===(a.g?2*d:null),"even terminal");
  else{
   A(a.c>=0&&a.c<=18&&!(a.c%2)&&((a.c+l)/10|0)===h,"odd terminal");
   let z=(a.c+l)%10;
   if(a.g)A(b.q.length===n+1&&b.q[n]===z+d&&b.c===null,"odd G");
   else A(b.q.length===n&&b.c===2*z,"odd F");
  }
  A(a.q.slice(0,51).some(x=>x%2),"fixed odd witness");
 }
}
function transform(rs,ints,delta){
 for(let [z,[l,h]] of ints.entries()){
  A(delta[z]>=-(h-l+1),"too much erasure");
  for(let t=0;t<rs.length-1;t++)for(let i=l;i<=h;i++)
   A(rs[t].p[i]===rs[t].p[i+1]&&rs[t].p[i]===rs[t].p[l]&&rs[t].q[i]===rs[t].q[l]&&rs[t+1].q[i]===rs[t+1].q[l],"not common loop");
 }
 return rs.map(r=>{
  let q=[],p=[];
  for(let i=0;i<r.q.length;i++){
   let z=ints.findIndex(([l,h])=>i>=l&&i<=h);
   if(z>=0&&delta[z]<0&&i<ints[z][0]-delta[z])continue;
   let copies=1+(z>=0&&i===ints[z][0]?Math.max(delta[z],0):0);
   for(let a=0;a<copies;a++){q.push(r.q[i]);p.push(r.p[i])}
  }
  p.push(r.p.at(-1));return {q,c:r.c,p,g:r.g};
 });
}
function lap(target){
 let delta=target.map((x,i)=>x-base24[i]);
 let a=transform(rows.slice(0,13),I0,delta),b=transform(rows.slice(12,25),I1,delta);
 V(a);V(b);A(eq(a.at(-1),b[0]),"midpoint");return [a,b];
}
function folded(n){
 let a=[...n.toString()].map(Number),m=a.length>>1;
 return {q:a.slice(0,m).map((x,i)=>x+a[a.length-i-1]),c:a.length%2?2*a[m]:null};
}
function seed(r){
 let hi=r.q.map(x=>Math.min(9,x)),lo=r.q.map((x,i)=>x-hi[i]).reverse();
 return BigInt(hi.join("")+(r.c===null?"":String(r.c/2))+lo.join(""));
}
function step(n){return n+BigInt([...n.toString()].reverse().join(""))}
function pump(r,ks,xs){return {q:r.q.flatMap((x,i)=>Array(1+(xs[ks.indexOf(i)]??0)).fill(x)),c:r.c}}
function stockRuns(r){
 return cuts.map(k=>{let x=r.q[k],l=k,h=k;while(r.q[l-1]===x)l--;while(r.q[h+1]===x)h++;return [x,h-l+1]});
}
A(rows.length===25&&P.long.length===142&&P.short.length===4,"input sizes");
V(rows);V(P.long);V(P.short);
A(eq(P.long.at(-1),P.short.at(-1)),"old endpoint");
for(let rs of [P.long,P.short])for(let t=0;t<rs.length-1;t++)for(let k of P.cuts)
 A(rs[t].p[k]===rs[t].p[k+1]&&rs[t+1].q[k]===rs[t+1].q[k+1],"old pump");
for(let [t,expected] of [[0,Array(8).fill(14)],[12,[17,11,17,11,17,11,17,13]],[24,base24]])
 A(stockRuns(rows[t]).map(x=>x[1]).join()===expected.join(),"stock shape");
A(rows.concat(P.long,P.short).every(r=>r.q.slice(0,51).some(x=>x%2)),"all fixed witnesses");
let count=0,results=[];
for(let xs of [[0,0,0,0,0],[1,2,3,4,5],[20,0,19,1,10],[7,11,17,23,31],[100,90,0,80,70]]){
 let target=target0.map((v,i)=>v+([0,2,3,4,6].includes(i)?xs[[0,2,3,4,6].indexOf(i)]:0));
 let T=transform(rows.slice(0,8),IT,target.map(v=>v-14));V(T);
 A(eq(T[7],pump(P.long[0],P.cuts,xs)),"T-L splice");
 let K=Math.floor(Math.min(target[0],target[2],target[4],target[6])/6);
 for(let k of [...new Set([0,1,Math.min(2,K),K])]){
  let cur=target.slice(),parts=[T];
  for(let r=0;r<k;r++){
   let [a,b]=lap(cur);A(eq(b.at(-1),parts[0][0]),"lap splice");parts.unshift(a,b);
   cur=cur.map((x,i)=>x+([-6,6,-6,6,-6,6,-6,3][i]));
  }
  let n=seed(parts[0][0]),nn=n;
  for(let part of parts)for(let t=0;t<part.length-1;t++){
   A(eq(folded(nn),part[t]),"num fold");A(nn.toString()!==[...nn.toString()].reverse().join(""),"pal");nn=step(nn);count++;
  }
  for(let t=0;t<142;t++){
   A(eq(folded(nn),pump(P.long[t],P.cuts,xs)),"long fold");A(nn.toString()!==[...nn.toString()].reverse().join(""),"long pal");nn=step(nn);count++;
  }
  let m=seed(pump(P.short[0],P.cuts,xs)),mm=m;
  for(let t=0;t<4;t++){
   A(eq(folded(mm),pump(P.short[t],P.cuts,xs)),"short fold");A(mm.toString()!==[...mm.toString()].reverse().join(""),"short pal");mm=step(mm);count++;
  }
  A(nn===mm,"numeric eq");A(m.toString().length-n.toString().length===36+6*k,"width");
  results.push({xs,k,K,width:n.toString().length,gain:145+24*k,terminal:cur[7],nine:[cur[0],cur[2],cur[4],cur[6]]});
 }
}
console.log(JSON.stringify({checks:count,results},null,2));
