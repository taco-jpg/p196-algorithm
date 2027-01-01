#!/usr/bin/env node
"use strict";
/*
Continuation of finite-family-calendar-firsthit-20270101.js
Maximal-growth coupled-calendar reduction, exact phase-18 exclusion,
and a genuine long-past/long-future phase-10 first hit.
No Lychrel existence claim; paper proof and finite independent arithmetic.

For the two-pair map and growth potential see 43653645e2a438e8cd17893c12000a21a41fc2f3.
If an actual palindrome is at q=18, r is even. Require the maximum-growth
head cycle 18 -> 9 -> 18 -> 9 -> 18. Exact prefix reachable sets:
t0: {0,2,4,6,8,10,12,14,16,18}
t1: {9,10,11,12,13,14,15,16,17,18}
t2: {18}
t3: {18}
t4: {}.
Thus no q18 palindrome on any indefinitely maintained 9<->18 cycle.
Small widths 2,3 are checked directly. q9 is odd.
On the other maximal tight cycle 8<->17, q17 is odd and the q8 state
following G has actual endpoints 1 and 7, hence is nonpal.
The max potential from the preceding checkpoint has just these two
tight directed simple cycles. For an actual orbit with width w(t)
such that t-2*(w(t)-w(0)) is bounded above, the sum of nonnegative
integer max-potential edge slacks is bounded. Eventually every edge
is tight. A finite directed graph with only the two disjoint tight
cycles has eventual residence on one of them (each other edge can
be traversed only finitely often). Consequently the orbit has a
finite positive decimal Lychrel tail. This does not require a
separate all-time odd-pair motif certificate.
In particular, an ACTUAL synchronized pair T,S with exact R^a(T)=R^b(S),
d=a-b=2*(width(S)-width(T))>0, would suffice: their simultaneous
growth calendars force an eventual periodic calendar of maximal mean.
The existence of such a synchronized pair, or any actual bounded-deficit
orbit, is not established. Finite FG packets cannot be substituted.

Minimum-growth phase10 obstruction strengthened: actual seed 1691500
first hits palindrome 5233333325 at time 15. Its genuine head sequence
1,2,5,10 repeats for 41 transitions (26 after the first hit).
This is a true first hit with substantial past AND future on the minimum
cycle, not a freely chosen palindromic starting state. It rules out any
claim that 8 preceding and 8 following minimum-cycle transitions alone
exclude phase10 first hits. It does not rule out every finite window or
global true-center arguments.
*/
const A=(b,m)=>{if(!b)throw Error(m)};
const R=n=>n+BigInt([...String(n)].reverse().join(""));
const pal=n=>String(n)===[...String(n)].reverse().join("");
const q=n=>{let s=String(n);return Number(s[0])+Number(s.at(-1))};
function step2(q,r,b){
 const h=Math.floor((r+b)/10),x=q%10,y=(q+h)%10,z=(r+Math.floor(q/10))%10;
 return q+h>=10?[1+x,z+y]:[x+y,z+(r+b)%10];
}
let S=Array.from({length:10},(_,i)=>2*i),p=18,trace=[S];
for(const next of [9,18,9,18]){
 const T=new Set();
 for(const r of S)for(let b=0;b<=1;b++){
  const [a,v]=step2(p,r,b);if(a===next)T.add(v);
 }
 p=next;S=[...T].sort((a,b)=>a-b);trace.push(S);
}
A(S.length===0,"q18 exclusion");
for(let n=10n;n<1000n;n++)if(q(n)===18&&pal(n)){
 let x=n,h=[q(x)];for(let t=0;t<4;t++){x=R(x);h.push(q(x))}
 A(h.join()!=="18,9,18,9,18","short widths");
}
let x=1691500n,values=[];
for(let t=0;t<=41;t++){
 A(q(x)===[1,2,5,10][t%4],"minimum cycle");
 if(t<15)A(!pal(x),"first hit prefix");
 values.push(x);x=R(x);
}
A(values[15]===5233333325n&&pal(values[15]),"actual q10 first hit");
console.log(JSON.stringify({phase18Trace:trace,seed:String(values[0]),firstHit:15,
 palindrome:String(values[15]),lastClock:41,last:String(values[41])},null,2));
