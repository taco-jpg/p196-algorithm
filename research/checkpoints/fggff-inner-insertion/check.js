'use strict';
// Exact normalized folded-column check for one fixed FGGFF insertion
// after the retained prefix [4,16,17], true center unchanged.
// This is not a general Lychrel exclusion.
const assert=(p,msg)=>{if(!p)throw Error(msg||'assertion failed')};
const graph=(()=>{
const F=[0,1,1,0,0];
const key=(l,h,b1,b2)=>l|(h<<5)|(b1<<10)|(b2<<14);
const decode=k=>[k&31,(k>>5)&31,(k>>10)&15,(k>>14)&15];
const bit=(v,t)=>(v>>t)&1;
let work=0, cap=2000000;
const cache=new Map();
function edges(k,q){
 const ck=k*19+q;if(cache.has(ck))return cache.get(ck);
 let [l,h,b1,b2]=decode(k),out=[];
 let qs=[q];
 function rec(t,v,ln,hn,bn1,bn2){
  if(++work>cap)throw Error("CAPPED");
  if(t===5){out.push({target:key(ln,hn,bn1,bn2),q:v,path:qs.slice()});return}
  let li=bit(l,t),hi=bit(h,t),lo=(v+li>=10)?1:0,a=v+li-10*lo;
  for(let ho=0;ho<2;ho++)if(Number(v+ho>=10)===hi){
    let b=v+ho-10*hi, w=F[t]?a+(t===1?b1:b2):a+b;
    qs.push(w);rec(t+1,w,ln|(lo<<t),hn|(ho<<t),t===1?b:bn1,t===2?b:bn2);qs.pop()
  }
 }
 rec(0,q,0,0,0,0);cache.set(ck,out);return out
}
let loops=new Map();for(let l=0;l<32;l++){let k=key(l,31^l,bit(l,1)?9:0,bit(l,2)?9:0);if(edges(k,9).some(e=>e.target===k&&e.q===9&&e.path.every(x=>x===9)))loops.set(k,l)}
let roots=[key(0,6,1,1)];for(let [i,q] of [4,16,17].entries()){
 let p=[ [4,9,10,1,2,4],[16,13,3,4,8,16],[17,15,10,4,8,17] ][i];
 roots=[...new Set(roots.flatMap(k=>edges(k,q).filter(e=>e.path.join()===p.join()).map(e=>e.target)))];
}

function safe(k){let [l,h]=decode(k);return bit(l|h,3)}
const sid=(k,prev,s)=>38*k+2*prev+s;
const unsid=x=>[Math.floor(x/38),Math.floor(x%38/2),x%2];
let importEdges=Array.from({length:19},()=>[]), states=[], index=new Map();
function add(x){if(!index.has(x)){index.set(x,states.length);states.push(x)}return index.get(x)}
for(let k of roots)for(let v=0;v<=18;v++)for(let e of edges(k,v)){
 let s=add(sid(e.target,v,safe(k)|safe(e.target)));
 importEdges[v].push([e.q,s]);
}
let trans=[];
for(let j=0;j<states.length;j++){
 let [k,prev,s]=unsid(states[j]), row=[];
 for(let v=0;v<=18;v++)for(let e of edges(k,v))if(e.q===prev){
  let n=add(sid(e.target,v,s|safe(k)|safe(e.target)));
  row.push([v,n]);
 }
 trans.push(row)
}
return {work,states,roots,importEdges,trans,cache:cache.size};
})();
const terminal=(()=>{
function decode(k){return [k&31,(k>>5)&31,(k>>10)&15,(k>>14)&15]}
function bit(v,t){return (v>>t)&1}
function unsid(x){return [Math.floor(x/38),Math.floor(x%38/2),x%2]}
const g=[0,1,1,0,0]
let termWork=0;
function terminal(k,p,cInit,sInit){
 let [l,h,b1,b2]=decode(k),out=new Set();
 let par=[p],extra=[false];for(let t=0;t<5;t++){par[t+1]=par[t]^g[t];extra[t+1]=extra[t]||(par[t]===1&&g[t]===1)}
 function center(p,c,lo,hi){if(!p)return c===null&&lo===hi?0:null;if(c===null||c<0||c>18||c%2||Number(c+lo>=10)!==hi)return null;return c+lo-10*hi}
 function rec(t,q,c,s){
  termWork++;
  if(t===5){if(q!==null&&q>=0&&q<=18&&c===cInit&&s)out.add(q);return}
  let li=bit(l,t),hi=bit(h,t),B=t===1?b1:b2;
  if(!extra[t]){
    if(q!==null)return;let d=center(par[t],c,li,hi);if(d===null)return;
    if(t===3)s|=li|hi;
    if(!g[t])rec(t+1,null,par[t]?2*d:null,s);
    else if(par[t])rec(t+1,d+B,null,s);
    else rec(t+1,null,2*B,s);
  }else{
    if(q===null||q<0||q>18)return;
    let lo=Number(q+li>=10),a=q+li-10*lo;
    for(let ho=0;ho<2;ho++)if(Number(q+ho>=10)===hi){
      let b=q+ho-10*hi,d=center(par[t],c,lo,ho);
      if(d===null)continue;
      let ss=s|(t===3?(li|hi|lo|ho):0);
      if(!g[t])rec(t+1,a+b,par[t]?2*d:null,ss);
      else {if(par[t])throw Error("second extra");rec(t+1,a+B,2*b,ss)}
    }
  }
 }
 rec(0,null,cInit,sInit);return [...out]
}
let accepts=[];for(let p=0;p<=1;p++)for(let c of (p?[0,2,4,6,8,10,12,14,16,18]:[null])){
 let end=[];for(let [i,x] of graph.states.entries()){
  let [k,prev,s]=unsid(x);
  if(terminal(k,p,c,s).includes(prev))end.push(i);
 }
 let empty=new Set();for(let k of graph.roots)for(let q of terminal(k,p,c,0))empty.add(q);
 accepts.push({p,c,end,empty:[...empty]})
}
return {termWork,accepts};
})();
const subset=(()=>{
let inv=Array.from({length:graph.states.length},()=>[]);
for(let [s,row] of graph.trans.entries())for(let [v,t] of row)inv[t].push([v,s])
let work=graph.work+terminal.termWork,cap=2000000,receipts=[];
for(let accept of terminal.accepts){
 if(!accept.end.length&&!accept.empty.length){receipts.push({p:accept.p,c:accept.c,states:0,live:0});continue}
 let A0=accept.end.slice().sort((a,b)=>a-b),I0=accept.empty.reduce((m,d)=>m|(1<<d),0);
 let rows=[],ix=new Map(),parent=[],words=[];
 function add(A,I,pr=null){
  let k=A.join(",")+"|"+I;if(ix.has(k))return ix.get(k);
  let id=rows.length;ix.set(k,id);rows.push({A,I,nxt:null});parent.push(pr);return id
 }
 add(A0,I0);
 for(let j=0;j<rows.length;j++){
  let {A,I}=rows[j],set=new Set(A),As=Array.from({length:19},()=>new Set());
  for(let t of A)for(let [v,s] of inv[t]){if(++work>cap)throw Error("CAPPED");As[v].add(s)}
  let nxt=[];
  for(let v=0;v<=18;v++){
   let ii=0;for(let [d,t] of graph.importEdges[v]){if(++work>cap)throw Error("CAPPED");if(set.has(t))ii|=1<<d}
   let aa=[...As[v]].sort((a,b)=>a-b);nxt.push(add(aa,ii,[j,v]))
  }
  rows[j].nxt=nxt
 }
 let adj=rows.map(({I,nxt})=>nxt.map((x,v)=>[v,x]).filter(([v])=>I>>v&1));
 let live=new Set(rows.map((_,i)=>i)),round=0;
 for(;;){let dead=[...live].filter(i=>!adj[i].some(([v,j])=>live.has(j)));if(!dead.length)break;round++;for(let i of dead)live.delete(i)}
 let witness=null;
 if(live.size){
  let i=[...live][0],root=i,V=[];while(parent[i]){let [pr,v]=parent[i];V.push(v);i=pr}
  let visited=new Map(),run=[];i=root;while(!visited.has(i)){visited.set(i,run.length);let [v,j]=adj[i].find(([v,x])=>live.has(x));run.push(v);i=j}
  witness={V,run,cycleAt:visited.get(i),root}
 }
 let literals=[];for(let [j,row] of rows.entries())if(row.I){let i=j,V=[];while(parent[i]){let [pr,v]=parent[i];V.push(v);i=pr}literals.push({V,d:[...Array(19).keys()].filter(v=>row.I>>v&1)})}
 receipts.push({p:accept.p,c:accept.c,states:rows.length,valid:rows.filter(x=>x.I).length,edges:adj.flat().length,live:live.size,round,witness,literals})
}
return {work,receipts}
})();
const rev=Array.from({length:graph.states.length},()=>[]);
for(let [i,row] of graph.trans.entries())for(let [v,j] of row)rev[j].push(i);
const live=new Set(terminal.accepts.flatMap(x=>x.end)),todo=[...live];
for(let i=0;i<todo.length;i++)for(let j of rev[todo[i]])if(!live.has(j)){live.add(j);todo.push(j)}
const gates=graph.importEdges.flatMap((row,v)=>row.filter(([d,i])=>live.has(i)).map(([d,i])=>[v,d])).sort((x,y)=>x[0]-y[0]||x[1]-y[1]);
assert(JSON.stringify(gates)==='[[3,2],[3,6],[9,6],[9,10]]');
assert(graph.states.length===5659&&graph.trans.flat().length===5963&&graph.importEdges.flat().length===168);
assert(live.size===296);
assert(subset.work===1160590&&subset.receipts.every(r=>r.live===0));
let literal=0;
function raw(x){let s=x.toString(),h=Math.floor(s.length/2);return {q:[...s.slice(0,h)].map((d,i)=>+d+ +s[s.length-1-i]),c:s.length%2?2*+s[h]:null}}
function reverse(x){return BigInt([...x.toString()].reverse().join(''))}
for(let cls of subset.receipts)for(let w of cls.literals??[]){
 let q=[4,16,17,...w.V],lo=q.map((x,i)=>i===0?0:Math.min(x,9)),hi=q.map((x,i)=>x-lo[i]);
 let x=BigInt(hi.join('')+(cls.p?String(cls.c/2):'')+lo.reverse().join('')),src=raw(x),widths=[];
 assert(src.q.join()===q.join()&&src.c===cls.c);
 for(let i=0;i<5;i++){let r=reverse(x);assert(r!==x);let y=x+r;widths.push(y.toString().length-x.toString().length);x=y}
 let a=raw(x);assert(widths.join()==='0,1,1,0,0'&&w.d.length===1&&a.q.join()===[4,16,17,w.d[0],...w.V].join()&&a.c===cls.c&&x!==reverse(x));literal++
}
assert(literal===27);
console.log(JSON.stringify({status:'COMPLETE_EMPTY_RECURRENT',states:graph.states.length,edges:graph.trans.flat().length,firstEdges:graph.importEdges.flat().length,terminalLive:live.size,gates,literal,work:subset.work,classes:subset.receipts.map(({p,c,states,valid,edges,live})=>({p,c,states,valid,edges,live}))}));
