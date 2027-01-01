#!/usr/bin/env node
"use strict";
/*
P196 finite-family calendar/first-hit checkpoint, 2027-01-01, agent 1076.
Original decimal reverse-and-add, no altered operation.
Paper proof plus executable finite arithmetic checks; NOT a Lean kernel receipt.
No existence claim.

1. Pointwise coverage even with exact skew coalescence is insufficient.
Let R be original reverse-add. A positive palindrome P doubles under R.
If doubling increases width, 2P has leading digit 1 and even last digit,
so cannot be a palindrome. Five consecutive palindromes would therefore
have one width w and last value 16P >= 16*10^(w-1) > 10^w, impossible.
Take S={R^j(89):0<=j<=4}. Every member is nonpal initially, each first
hits the SAME palindrome 8813200023188 at time 24-j, and at every
t>=0 some member is nonpal (otherwise five consecutive palindromes).
The equality R^a(R^i(89))=R^(a+i-j)(R^j(89)) is exact when a+i>=j.
This example does not assume the five simultaneous calendars equal.

2. Universal skew/calendar rigidity.
For any actual integer of width >=2 put q=first+last (1..18);
c in {0,1} is the carry into its most significant original column.
g=1 iff q+c>=10. Then q' = 2q+c if g=0, else 1+(q mod10).
For p(q)=-floor(log2 q), exact 36 edges satisfy
    4g-1+p(q)-p(q') >=0.
For the second potential m=[-3,-2,-2,-1,-1,-1,-1,-1,-1,-2,0,...,0],
    1-2g+m(q)-m(q')>=0.
Thus 1/4 <= asymptotic growth density <= 1/2 whenever the density exists;
finite intervals have only bounded endpoint errors.
On any interval of length L, 4*#G-L >= p(end)-p(start) >= -4.
If two actual seeds T,S have identical simultaneous growth calendars
and R^a(T)=R^b(S), a>b, d=a-b, Delta=width(S)-width(T), then
g_T(t+d)=g_T(t) for t>=b and every d-window from b has exactly Delta G.
Consequently d<=4Delta and 2Delta<=d. If d=4Delta, each positive slack
can occur only finitely often since summed slack is bounded along this
periodic calendar. The tight graph has just one directed simple cycle
1->2->5->10->1, with FFFG. Hence eventually the genuine head cycle is
exactly that cycle. If d=2Delta, the only tight simple cycles are
8->17->8 and 9->18->9 (each FG).
The existing exact genealogy ab65a73c5c1b54acae156d88b2f56ed17bafd184
has d=145+24k, Delta=36+6k, hence d-4Delta=1. Those unshifted
calendars cannot be identical all-time. In fact its finite source T
starts q=1 and S q=2, different phases; the raw restriction is NOT a
contradiction to that valid genealogy. Advancing T by one known F
gives d'=144+24k=4Delta, so phase-aligned all-time synchronization
would force eventual minimum-cycle rigidity, but is NOT established.
A finite synchronized interval spanning m complete lag periods after
the splice would require m*(d-4Delta)<=4.

3. New exact 2-pair palindrome exclusion at the minimum cycle q=2.
For width>=4 let q,r be the first two reflected digit sums. Both even
at a palindrome. Let b in {0,1} be the high-side incoming carry into
the second column, from the unobserved deeper digits. This is the only
unobserved choice needed for these two exact columns.
Set H=(r+b)/10 floored, y=(r+b)%10,
X=q%10, Y=(q+H)%10, Z=(r+floor(q/10))%10.
If q+H<10 (F), output pair sums (X+Y,Z+y).
Otherwise (G), output pair sums (1+X,Z+Y), reflecting the genuine new
head digit and shift, not a fixed-width truncation. Width never shrinks,
so both pairs exist throughout; b may vary arbitrarily each clock,
an overapproximation that contains every actual carry history.
From q=2 and r in {0,2,...,18} follow required q sequence
5,10,1,2,5,10,1,2. Reachable r sets:
t0 [0,2,4,6,8,10,12,14,16,18]
t1 [0,1,4,5,8,9,12,13,16,17]
t2 [0,1,2,3,8,9,10,11,16,17,18]
t3 [0,1,2,3,4,8,9,10]
t4 [0,1,2,3,4,5,6,7,8,9,16,17,18]
t5 [9,12,13,14,15,16,17]
t6 [18]
t7 [10]
t8 [].
Thus a palindrome at q=2 is impossible if the next 8 actual transitions
stay on the cycle. The remaining small widths 2 and 3 are directly
checked. q=1,5 nonpal by odd head; q=10 is NOT excluded. Example actual
palindrome 523382283325 stays on this very head cycle for 58 transitions.
A q=10 palindrome produced by the preceding F at q=5 requires no
carry at any physical column: at each mirrored pair output equality
forces low incoming carry = high incoming carry (difference at most 1);
at the head no growth and low incoming 0, hence alternating carry
recurrences force every carry 0, including the true center.
A finite family proof still needs all-time calendar synchronization
(or another global invariant) and elimination/transfer of q=10 hits.
No claims about actual infinite seed or a completed first-hit contradiction.
*/
const A=(b,m)=>{if(!b)throw Error(m)};
const rev=n=>BigInt([...String(n)].reverse().join(""));
const R=n=>n+rev(n);
const pal=n=>n===rev(n);
const q=n=>{const s=String(n);return Number(s[0])+Number(s.at(-1))};
const next={1:2,2:5,5:10,10:1};
let z=89n,vals=[];
for(let t=0;t<=24;t++){vals.push(z);z=R(z)}
A(vals.slice(0,24).every(n=>!pal(n))&&vals[24]===8813200023188n,"89 first hit");
let p=Array.from({length:19},(_,i)=>i===0?0:-Math.floor(Math.log2(i)));
let m=[0,-3,-2,-2,-1,-1,-1,-1,-1,-1,-2,0,0,0,0,0,0,0,0];
let tightMin=[],tightMax=[];
for(let a=1;a<=18;a++)for(let c=0;c<2;c++){
 const g=+(a+c>=10),b=g?1+a%10:2*a+c;
 const u=4*g-1+p[a]-p[b],v=1-2*g+m[a]-m[b];
 A(u>=0&&v>=0,"potential");
 if(!u)tightMin.push([a,b]);if(!v)tightMax.push([a,b]);
}
function cycles(edges){
 const ans=new Set();
 function go(start,path){
  for(const [a,b] of edges)if(a===path.at(-1)){
   if(b===start)ans.add(path.join(","));
   else if(b>start&&!path.includes(b))go(start,[...path,b]);
  }
 }
 for(let a=1;a<=18;a++)go(a,[a]);
 return [...ans].sort();
}
A(JSON.stringify(cycles(tightMin))===JSON.stringify(["1,2,5,10"]),"min cycles");
A(JSON.stringify(cycles(tightMax))===JSON.stringify(["8,17","9,18"]),"max cycles");
function step2(q,r,b){
 const H=Math.floor((r+b)/10),y=(r+b)%10;
 const X=q%10,Y=(q+H)%10,Z=(r+Math.floor(q/10))%10;
 return q+H>=10?[1+X,Z+Y]:[X+Y,Z+y];
}
let S=Array.from({length:10},(_,i)=>2*i),phase=2,trace=[S];
for(let i=0;i<8;i++){
 const target=next[phase],T=new Set();
 for(const r of S)for(let b=0;b<2;b++){
  const [a,v]=step2(phase,r,b);if(a===target)T.add(v);
 }
 phase=target;S=[...T].sort((a,b)=>a-b);trace.push(S);
}
A(S.length===0,"q=2 exclusion");
function run(n){
 let t=0;
 while(t<100){const v=R(n);if(next[q(n)]!==q(v))break;n=v;t++;}
 return t;
}
for(let n=10n;n<1000n;n++)if(pal(n)&&q(n)===2)A(run(n)<8,"short width");
A(pal(523382283325n)&&run(523382283325n)===58,"q10 example");
console.log(JSON.stringify({firstHitSeeds:vals.slice(0,5).map(String),firstHits:[24,23,22,21,20],
  commonHit:String(vals[24]),minCycles:cycles(tightMin),maxCycles:cycles(tightMax),
  q2Trace:trace,q10Palindrome:"523382283325",q10CycleTransitions:58},null,2));
