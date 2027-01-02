"use strict";
const assert=require("node:assert/strict");
// Growth checkpoint exact graph / backward-language prototype.
// Pair alphabet 0..9 equal, 10=(0,9),11=(9,0); center none=10.
// Clock-specific port state g=0: 4 started+init, g=1:40 started+init.
// Every transition is unchanged original Transition/emit.
// Do not infer closure from bounded products or protected examples.
const label=(a,b)=>a===b?a:a===0&&b===9?10:a===9&&b===0?11:-1;
function fields(g,s){if(s===(g?40:4))return [0,g,g?1:-1,false];return g?[Math.floor(s/20),Math.floor(s/10)%2,s%10,true]:[Math.floor(s/2),s%2,-1,true]}
function next(g,s,q,b){let[l,v,d,st]=fields(g,s);if(q<0||q>18||(!st&&!q)||Math.floor((q+b)/10)!==v)return null;let u=Math.floor((q+l)/10);return [g?20*u+10*b+(q+b)%10:2*u+b,(q+l)%10+(g?d:(q+b)%10),label(q-9*v,q-9*u)]}
function term(g,s,c){let[l,v,d,st]=fields(g,s);return(st||c>0)&&(c===null?l===v:c<=18&&c%2===0&&Math.floor((c+l)/10)===v)}
function extra(g,s,c){let[l,v,d]=fields(g,s);return g&&c!==null?(c+l)%10+d:null}
function center(g,s,c){let[l,v,d]=fields(g,s);return g?(c===null?2*d:null):(c===null?null:2*((c+l)%10))}

function classify(mode){
 let reports=[];
 for(let a=1;a<=9;a++)for(let b=1;b<=9;b++)for(let p=1;p<=9;p++)for(let c=mode==='R'?1:0;c<=9;c++){
  let e=p+c,d=b-e;if(d<0||a!==9-d||a+b<10||e>9)continue;
  let ss=[],id=new Map,edges=[],ends=[],heads=[];
  function get(s){let k=s.join(',');if(!id.has(k)){id.set(k,ss.length);ss.push(s)}return id.get(k)}
  for(let h0=0;h0<2;h0++){let z=next(1,40,a+b,h0);if(!z||z[1]!==e)continue;for(let h1=0;h1<2;h1++){
   let Z=next(0,4,e,h1);if(!Z)continue;
   if(mode==='L'&&Z[1]===a+p)heads.push(get([z[0],Z[0],a,b,1]));
   if(mode==='R'&&Z[1]-c>=0&&Z[1]-c<=9)heads.push(get([z[0],Z[0],p,a,Z[1]-c]));
  }}
  if(!heads.length)continue;
  for(let i=0;i<ss.length;i++){
   let E=[],T=[];
   if(mode==='L'){
    let [P,S,x,y,k]=ss[i];
    for(let X=0;X<10;X++)for(let Y=0;Y<10;Y++)for(let h=0;h<2;h++){let z=next(1,P,X+Y,h);if(!z||z[1]!==x+Y)continue;for(let v=0;v<2;v++){let Z=next(0,S,x+Y,v);if(Z&&Z[1]===X+(k?c:y))E.push({to:get([z[0],Z[0],X,Y,0]),X,Y})}}
    if(term(1,P,null)&&center(1,P,null)===2*x&&term(0,S,2*x)&&center(0,S,2*x)===2*(k?c:y))T.push(null);
    for(let z=0;z<10;z++)if(term(1,P,2*z)&&extra(1,P,2*z)===x+z)for(let v=0;v<2;v++){let Z=next(0,S,x+z,v);if(Z&&Z[1]===z+(k?c:y)&&term(0,Z[0],null))T.push(z)}
   }else{
    let [P,S,xx,x,y]=ss[i];
    for(let X=0;X<10;X++)for(let h=0;h<2;h++){let z=next(1,P,X+y,h);if(!z||z[1]!==x+y)continue;for(let v=0;v<2;v++){let Z=next(0,S,x+y,v),Y=Z?Z[1]-xx:-1;if(Y>=0&&Y<=9)E.push({to:get([z[0],Z[0],x,X,Y]),X,Y:y})}}
    if(y===x&&term(1,P,null)&&center(1,P,null)===2*x&&term(0,S,2*x)&&center(0,S,2*x)===2*xx)T.push(null);
    let z=y;if(term(1,P,2*z)&&extra(1,P,2*z)===x+z)for(let v=0;v<2;v++){let Z=next(0,S,x+z,v);if(Z&&Z[1]===xx+x&&term(0,Z[0],null))T.push(z)}
   }
   edges.push(E);ends.push(T);
  }
  let rev=Array.from({length:ss.length},()=>[]);for(let i=0;i<ss.length;i++)for(let q of edges[i])rev[q.to].push(i);
  let Q=[],live=new Set;for(let i=0;i<ss.length;i++)if(ends[i].length){Q.push(i);live.add(i)}for(let j=0;j<Q.length;j++)for(let i of rev[Q[j]])if(!live.has(i)){live.add(i);Q.push(i)}
  let indeg=new Map([...live].map(i=>[i,0]));for(let i of live)for(let q of edges[i])if(live.has(q.to))indeg.set(q.to,indeg.get(q.to)+1);let topo=[...live].filter(i=>indeg.get(i)===0);for(let j=0;j<topo.length;j++)for(let q of edges[topo[j]])if(live.has(q.to)){indeg.set(q.to,indeg.get(q.to)-1);if(indeg.get(q.to)===0)topo.push(q.to)}
  let accepted=[],cyclic=topo.length<live.size;assert(!cyclic);
  function go(i,H,L){for(let z of ends[i])accepted.push(BigInt(H.join('')+(z===null?'':z)+L.slice().reverse().join('')).toString());for(let q of edges[i])if(live.has(q.to))go(q.to,[...H,q.X],[...L,q.Y])}for(let i of heads)if(live.has(i))go(i,[a],[b]);
  reports.push({a,b,p,c,d,N:ss.length,E:edges.reduce((a,b)=>a+b.length,0),live:live.size,accepted});
 }
 return reports;
}
let L=classify('L'),R=classify('R');let hits=L.filter(x=>x.accepted.length);assert.equal(L.length,45);assert.equal(R.length,80);assert.deepEqual(hits.flatMap(x=>x.accepted),["945","936","927","918"]);assert(R.every(x=>!x.accepted.length));
const rev=n=>BigInt([...n.toString()].reverse().join("")),f=n=>n+rev(n);
for(let t of hits)for(let ns of t.accepted){let n=BigInt(ns),X=10n**BigInt(ns.length),m=n+BigInt(t.p)*X+BigInt(t.c-t.b),z=10n*(n-BigInt(t.b)+BigInt(t.c))+BigInt(t.p);assert.equal(f(f(n)),f(m));assert.equal(f(f(m)),f(z));}
console.log(JSON.stringify({Lcases:L.length,Rcases:R.length,Lmax:Math.max(...L.map(x=>x.N)),Rmax:Math.max(...R.map(x=>x.N)),hits,Rlive:R.reduce((a,b)=>a+b.live,0),Llive:L.reduce((a,b)=>a+b.live,0)}));
