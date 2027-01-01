'use strict';
const assert=require('node:assert/strict');
const R=n=>BigInt([...String(n)].reverse().join(''));
const alt=(p,a,b)=>Array.from({length:p},(_,i)=>i%2?b:a).join('');
const rep=(d,p)=>String(d).repeat(p);
function start(p){
 const W=10n**BigInt(p),X=100000n*W,Y=10n*X,ps=alt(p,'7','4'),P=BigInt(ps),C=alt(p,'2','5');
 assert.equal(ps,[...ps].reverse().join(''));assert.equal(11n*P+4n*(W+1n),BigInt('1'+rep(2,p)+'1'));
 const b=3n*X/10n+23n,V=400n*W+100n*P+17n,B=b+V+1n,N=(X-1n)*(b*X+B);
 const n1=N+R(N),q=BigInt('125'+C+'61'+'984'+ps+'38');
 assert.equal(n1,(Y-1n)*q);assert.equal(String(n1),'125'+C+'61972'+rep(2,p)+'118015'+C+'62');
 const n2=n1+R(n1),b2=BigInt('38'+rep(7,p+2)),B2=BigInt('28'+rep(2,p+2)+'17');
 assert.equal(B2-b2-1n,BigInt('2783'+rep(4,p)+'39'));
 assert.equal(n2,(Y-1n)*(b2*Y+B2));
 assert.equal(String(n2),'38'+rep(7,p+2)+'2783'+rep(4,p)+'3971'+rep(7,p+2)+'83');
 assert.deepEqual([String(N).length,String(n1).length,String(n2).length],[3*p+15,3*p+16,3*p+16]);
 for(let n of [N,n1,n2])assert.notEqual(n,R(n));
 return {n2,X,Y};
}
// Each symbolic length is a*p+b. For p>=5, its sign follows the slope
// (verified at p=5) or is constant. All additions below are original digits.
const add=(x,y)=>[x[0]+y[0],x[1]+y[1]],sub=(x,y)=>[x[0]-y[0],x[1]-y[1]];
function sign(x){if(!x[0])return Math.sign(x[1]);assert(Math.sign(5*x[0]+x[1])===Math.sign(x[0]));return Math.sign(x[0])}
function app(L,d,len){if(!len[0]&&!len[1])return;assert(sign(len)>0);if(L.length&&L.at(-1)[0]===d)L.at(-1)[1]=add(L.at(-1)[1],len);else L.push([d,len])}
function con(L,s){for(let d of s)app(L,+d,[0,1])}
function step(q){
 const A=q.slice().reverse().map(([d,L])=>[d,L.slice()]),B=q.map(([d,L])=>[d,L.slice()]);
 let i=0,j=0,c=0,out=[];
 while(i<A.length&&j<B.length){
  const a=A[i],b=B[j],z=sign(sub(a[1],b[1])),len=z<=0?a[1]:b[1];
  let v=a[0]+b[0]+c;app(out,v%10,[0,1]);c=Math.floor(v/10);
  const rem=sub(len,[0,1]);
  if(rem[0]||rem[1]){assert(sign(rem)>0);v=a[0]+b[0]+c;app(out,v%10,rem);c=Math.floor(v/10)}
  if(z<=0)i++;else a[1]=sub(a[1],len);
  if(z>=0)j++;else b[1]=sub(b[1],len);
 }
 assert.equal(i,A.length);assert.equal(j,B.length);if(c)app(out,1,[0,1]);
 return {q:out.reverse(),g:c};
}
let b=[];con(b,'38');app(b,7,[1,2]);con(b,'2783');app(b,4,[1,0]);con(b,'3971');app(b,7,[1,2]);con(b,'83');
let rows=[b],g=[];
for(let t=0;t<5;t++){let r=step(rows.at(-1));rows.push(r.q);g.push(r.g)}
assert.deepEqual(g,[0,1,0,0,1]);
const render=(q,p)=>q.map(([d,[a,b]])=>rep(d,a*p+b)).join('');
const event=p=>'18319'+rep(8,p-1)+'4665391'+rep(2,p-3)+'1936753'+rep(8,p-1)+'9247';
for(let p of [3,5,7,11,25,81]){
 let {n2:n,X,Y}=start(p);
 for(let t=0;t<6;t++){
  assert.equal(String(n),render(rows[t],p));assert.notEqual(n,R(n));
  if(t<5)n+=R(n)
 }
 assert.equal(String(n),event(p));assert.equal(String(n).length,3*(p+6));assert.equal(+String(n)[0]+ +String(n).at(-1),8);
 for(let F of [X-1n,Y-1n,10n*Y-1n])assert.notEqual(n%F,0n);
}
let {n2:n,X,Y}=start(1);
for(let t=0;t<5;t++){assert.notEqual(n,R(n));let m=n+R(n);assert.equal(String(m).length-String(n).length,g[t]);n=m}
assert.equal(String(n),'183194665388367539247');assert.notEqual(n,R(n));
for(let F of [X-1n,Y-1n,10n*Y-1n])assert.notEqual(n%F,0n);
// Exact 9*n event polynomial obtained directly from symbolic decimal runs.
let C=new Map,pos=[0,0];
for(let [d,len] of rows[5].slice().reverse()){
 const end=add(pos,len);for(let [e,s] of [[end,1n],[pos,-1n]]){assert(e[1]>=0);C.set(e[0],(C.get(e[0])||0n)+BigInt(d)*s*10n**BigInt(e[1]))}pos=end;
}
assert.deepEqual([...C].sort((a,b)=>b[0]-a[0]).map(([i,c])=>[i,String(c)]),[[3,'1648790000000000000'],[2,'-380114790000000'],[1,'-2569215000'],[0,'3223']]);
const core=[];
for(let s of [5,6,7]){
 const d=10n**BigInt(s);let v=[...C].reduce((a,[i,c])=>a+c*d**BigInt(3-i),0n);assert.notEqual(v,0n);if(v<0n)v=-v;
 while(v%2n===0n)v/=2n;while(v%5n===0n)v/=5n;
 core.push(String(v));assert(v<10n**BigInt(s+5)-1n);if(s===7)assert.notEqual(v%(10n**BigInt(s+3)-1n),0n)
}
assert.deepEqual(core,['58831839','275319','296227900089']);
// At the event group the 3 equal blocks of m=p+6 digits. Their
// outer two reflected residue sums are invariant under any same-folded alias.
for(let p of [3,5,11]){
 const s=event(p),m=p+6,P=[s.slice(0,m),s.slice(m,2*m),s.slice(2*m)];
 assert.deepEqual(P,['18319'+rep(8,p-1)+'46','65391'+rep(2,p-3)+'1936','753'+rep(8,p-1)+'9247']);
}
for(let P of [['1831946','6538836','7539247'],['18319888846','65391221936','75388889247']]){
 const m=P[0].length,ends=(b,j)=>+b[j]+ +b[m-1-j];
 assert.equal(P.reduce((s,b)=>s+ends(b,0),0),33);
 assert.equal(P.reduce((s,b,i)=>s+(i%2?-1:1)*ends(b,0),0),9);
 assert.equal(P.reduce((s,b,i)=>s+(i%2?-1:1)*ends(b,1),0),13);
}
console.log(JSON.stringify({startOddPmin:1,rankGainRetained:true,postEventCalendar:'FGFFG',symbolicPmin:5,smallP:[1,3],rows:rows.map(q=>render(q,5)),eventCore:core,headRaw:8,aliasPairSums:[33,9,13],scope:'all odd p rank+1 retention and first two-growth event, no original release-family reentry or stated pure factors'}));
