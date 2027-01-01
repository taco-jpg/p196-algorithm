// Exact four-column necessary gate for specific t18 wrap-shadow return.
// Original folded Walk: state [low,high,delay], clock given.
// Source q first two blocks [10,8],[8,10] (first bit rise at block1).
// Target strict shadow pairs [1,8] or [8,1], any high/low aliases.
// All inward carries enumerated; no terminal restriction needed for negative.
'use strict';const assert=require('node:assert/strict');
const gs=[...'100010100100011000'].map(Number);
function ini(g){return [0,g,g?1:-1]}
function step(g,S,q){let [l,h,d]=S,R=[];for(let b=0;b<=1;b++){if(+(q+b>=10)!==h)continue;let L=+(q+l>=10),u=(q+l)%10,v=(q+b)%10;R.push({s:[L,b,g?v:-1],q:g?u+d:u+v})}return R}
function paths(S,x,target){
 let memo=new Int8Array((gs.length+1)*19),yes=q=>target.includes(q);
 function can(t,q){let ix=t*19+q;if(memo[ix])return memo[ix]===1;if(t===gs.length){let z=yes(q);memo[ix]=z?1:2;return z}let z=step(gs[t],S[t],q).some(e=>can(t+1,e.q));memo[ix]=z?1:2;return z}
 let out=[],st=[];function rec(t,q){if(t===gs.length){if(yes(q))out.push({S:st.slice(),q});return}for(let e of step(gs[t],S[t],q))if(can(t+1,e.q)){st.push(e.s);rec(t+1,e.q);st.pop()}}if(can(0,x))rec(0,x);return out
}
function pair(S,a,b){let I=a?[8,10]:[10,8],T=b?[[8,17],[1,10]]:[[1,10],[8,17]],out=[];for(let p of paths(S,I[0],T[0]))for(let q of paths(p.S,I[1],T[1]))out.push(q.S);return out}
const roots=pair(gs.map(ini),0,0);
assert.equal(roots.length,128);
for(const b of [0,1])assert.equal(roots.flatMap(S=>pair(S,1,b)).length,0);
console.log({calendar:gs.join(''),twoColumnPaths:128,fourColumnPaths0:0,fourColumnPaths1:0});
