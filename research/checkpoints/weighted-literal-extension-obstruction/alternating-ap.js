// Alternating virtual append+replace-head and prepend+replace-tail,
// weighted relation f^3(n)=f(M), genuine original arithmetic.
// Endpoint analysis with modular delta mod3 and exact mantissa bounds as in gap2 append.
'use strict';const assert=require('node:assert/strict');
function headStep(a,u,h){let q=a+u,g=+(q+h>=10);return [g?1:q+h,q%10,g]}
const key=(a,u,g,ph)=>a+','+u+','+g+','+ph;let HE=[];
for(let ph of [0,1])for(let a=1;a<=9;a++)for(let u=0;u<=9;u++)for(let h1=0;h1<=1;h1++){
 let [p,v,g1]=headStep(a,u,h1);for(let h2=0;h2<=1;h2++){
 let [r,w,g2]=headStep(p,v,h2);for(let h3=0;h3<=1;h3++){
 let [s,z,g3]=headStep(r,w,h3),gn=g1+g2+g3-1;if(gn<0||gn>1)continue;
 let lo=v*10**(g1+2)+w*10**(g1+g2+2),hi=(v+1)*10**(g1+2)+(w+1)*10**(g1+g2+2),m=ph?u:a,unit=ph?a:u;
 for(let d=-8;d<=18;d++){if(d%3||((d-unit-p-r)%10+10)%10)continue;
 if(lo>900*(m+1)+1000*d+18||hi<900*m+1000*d-18)continue;
 for(let b=1;b<=9;b++){let c=m+d-b;if(c<0||c>9)continue;
 if(![0,1].some(h=>headStep(b,c,h)[2]===gn))continue;
 HE.push({from:key(a,u,g1,ph),to:key(b,c,gn,1-ph),d,g:[g1,g2,g3].join('')});
 }}}}}
let V=[...new Set(HE.flatMap(e=>[e.from,e.to]))],L=new Set(V);
while(true){let N=new Set(HE.filter(e=>L.has(e.from)&&L.has(e.to)).map(e=>e.from));if(N.size===L.size)break;L=N}
let adj=new Map(V.map(v=>[v,HE.filter(e=>e.from===v).map(e=>e.to)])),reach=new Map();
for(let v of L){let r=new Set([v]),q=[v];for(let i=0;i<q.length;i++)for(let z of adj.get(q[i]))if(L.has(z)&&!r.has(z)){r.add(z);q.push(z)}reach.set(v,r)}
let SCC=[],done=new Set();for(let v of L)if(!done.has(v)){let S=[...L].filter(z=>reach.get(v).has(z)&&reach.get(z).has(v));for(let z of S)done.add(z);if(S.length>1||adj.get(v).includes(v))SCC.push(S.sort())}
assert.equal(HE.length,2434);assert.equal(V.length,196);assert.equal(L.size,27);
assert.deepEqual(SCC,[['2,6,0,0','3,5,0,1','5,3,0,0','6,2,0,1','8,0,0,0'],['3,6,0,0','3,6,0,1','6,3,0,0','6,3,0,1','9,0,0,0','9,0,0,1'],['8,9,1,0','9,8,1,1'],['9,9,1,0','9,9,1,1']]);
// For each FGF SCC, paired layer (L_i,R_i); q0=L_i+R_i,
// q1=L_i+R_prev, q2=L_prev+R_prev. Source after AP has one new outer layer.
// Full true literal digit output equality at F clocks after 3 and 5 original steps.
function st(g){return [0,g,g?1:-1]}
function step(g,S,q){let [l,h,d]=S,R=[];for(let b=0;b<=1;b++){if(+(q+b>=10)!==h)continue;let L=+(q+l>=10),u=(q+l)%10,v=(q+b)%10;R.push({s:[L,b,g?v:-1],q:g?u+d:u+v,u,v})}return R}
function macro(S,q0,q1,q2){let R=[];for(let a of step(0,S[0],q0))for(let b of step(1,S[1],a.q))for(let c of step(0,S[2],b.q))for(let f of step(0,S[5],q1))if(c.u===f.u&&c.v===f.v)for(let d of step(1,S[3],c.q))for(let e of step(0,S[4],d.q))for(let h of step(0,S[6],q2))if(e.u===h.u&&e.v===h.v)R.push({S:[a.s,b.s,c.s,d.s,e.s,f.s,h.s],heads:[a.q,b.q,c.q,d.q,e.q]});return R}
function terminal(S,p){let [s0,s1,s2,s3,s4,s5,s6]=S;
// true even source, F y0 even, G z0 odd, F y1 odd, G z1 even, F y2 even.
if(s0[0]!==s0[1]||s1[0]!==s1[1])return false;
let c2=2*s1[2];if(+(c2+s2[0]>=10)!==s2[1])return false;
let y1=(c2+s2[0])%10,c5=2*p[1];if(+(c5+s5[0]>=10)!==s5[1]||(c5+s5[0])%10!==y1)return false;
let c3=2*y1;if(+(c3+s3[0]>=10)!==s3[1])return false;
let extra=(c3+s3[0])%10+s3[2],q6=p[0]+p[1];
for(let a of step(0,s4,extra))if(a.s[0]===a.s[1])for(let b of step(0,s6,q6))if(b.s[0]===b.s[1]&&a.u===b.u&&a.v===b.v)return true;
return false}
function odd(S,p,C){let [s0,s1,s2,s3,s4,s5,s6]=S;
 if(+(2*C+s0[0]>=10)!==s0[1])return false;let c1=2*((2*C+s0[0])%10);
 if(+(c1+s1[0]>=10)!==s1[1])return false;let ex2=(c1+s1[0])%10+s1[2];
 for(let a of step(0,s2,ex2))if(a.s[0]===a.s[1])for(let b of step(0,s5,C+p[1]))if(b.s[0]===b.s[1]&&a.u===b.u&&a.v===b.v){
  for(let d of step(1,s3,a.q))if(d.s[0]===d.s[1]){
   let c4=2*d.s[2];
   for(let e of step(0,s4,d.q))if(+(c4+e.s[0]>=10)===e.s[1])
    for(let h of step(0,s6,p[0]+p[1]))if(+(2*C+h.s[0]>=10)===h.s[1]&&e.u===h.u&&e.v===h.v&&(c4+e.s[0])%10===(2*C+h.s[0])%10)return true;
  }
 }return false}
function graph(s,ls,rs,want){
 let A=[];for(let l of ls)for(let r of rs)A.push([l,r]);
 let H=macro([0,1,0,1,0,0,0].map(st),s,s,s).filter(x=>x.heads.join()===want);
 let Q=[],ids=new Map(),E=[],T=[],O=[];
 function add(S,p){let k=JSON.stringify([S,p]),i=ids.get(k);if(i===undefined){i=Q.length;ids.set(k,i);Q.push({S,p});E.push([]);T.push(terminal(S,p));O.push(Array.from({length:10},(_,C)=>odd(S,p,C)))}return i}
 for(let p of A)for(let h of H)add(h.S,p);
 for(let i=0;i<Q.length;i++){let {S,p}=Q[i];for(let w of A)for(let z of macro(S,w[0]+w[1],w[0]+p[1],p[0]+p[1]))E[i].push(add(z.S,w))}
 return {H:H.length,V:Q.length,E:E.reduce((s,x)=>s+x.length,0),even:T.filter(Boolean).length,odd:O.flat().filter(Boolean).length}
}
let g8=graph(8,[3,6],[0,3,6],'17,8,17,8,17'),g9=graph(9,[3,6,9],[0,3,6],'18,9,18,9,18');
assert.deepEqual(g8,{H:4,V:32,E:8,even:0,odd:0});
assert.deepEqual(g9,{H:4,V:36,E:0,even:0,odd:0});
console.log({SCC,g8,g9});
// The two remaining GFG SCCs add paired9 layers, analytically excluded
// by strictly increasing low cap subtraction across fixed number of clocks.
