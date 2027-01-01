// Exact four-clock GF GF SCC contamination and factor exclusion.
// All ordinary port transitions, no width cutoff. Not Lean kernel verified.
function analyze(){
 const G=[1,0,1,0],I=[11,0,11,0],bad=[0,0,1,0,0];
 const enc=a=>a.reduce((s,x)=>40*s+x,0),dec=n=>{let a=[];for(let i=0;i<4;i++){a.unshift(n%40);n=Math.floor(n/40)}return a};
 const one=(g,s,q)=>{let l=Math.floor(s/20),h=Math.floor(s/10)%2,d=s%10,out=[];for(let b=0;b<2;b++)if(Math.floor((q+b)/10)===h){let u=(q+l)%10,v=(q+b)%10;out.push([20*Math.floor((q+l)/10)+10*b+(g?v:0),u+(g?d:v)])}return out};
 const cache=new Map;
 function arcs(id,first=false){if(!first&&cache.has(id))return cache.get(id);const a=dec(id),out=[];function rec(i,qs,ns){const q=qs.at(-1);if(i===4){out.push({t:enc(ns),x:qs[0],y:q,qs});return}if(first&&q===0)return;for(const [t,y] of one(G[i],a[i],q))rec(i+1,[...qs,y],[...ns,t])}for(let q=0;q<=18;q++)rec(0,[q],[]);if(!first)cache.set(id,out);return out}
 const s=enc(I),first=arcs(s,true),seen=new Set(first.map(e=>e.t)),todo=[...seen];for(let i=0;i<todo.length;i++)for(const {t} of arcs(todo[i]))if(!seen.has(t)){seen.add(t);todo.push(t)}
 const rev=new Map;for(const v of todo)for(const {t} of arcs(v)){if(!rev.has(t))rev.set(t,[]);rev.get(t).push(v)}
 // iterative Kosaraju
 let visited=new Set,order=[];for(const v of todo){if(visited.has(v))continue;visited.add(v);const stack=[[v,0]];while(stack.length){let f=stack.at(-1),es=arcs(f[0]);if(f[1]===es.length){order.push(f[0]);stack.pop();continue}let w=es[f[1]++].t;if(!visited.has(w)){visited.add(w);stack.push([w,0])}}}
 let id=new Map,components=[];for(let j=order.length-1;j>=0;j--){const v=order[j];if(id.has(v))continue;let k=components.length,q=[v];id.set(v,k);for(let i=0;i<q.length;i++)for(const u of rev.get(q[i])||[])if(!id.has(u)){id.set(u,k);q.push(u)}components.push(q)}
 // Each contaminated SCC admits a closed walk containing the forbidden factor.
 let records=[];for(let k=0;k<components.length;k++){let C=components[k],cyclic=C.length>1||arcs(C[0]).some(e=>e.t===C[0]);if(!cyclic)continue;let witness=null;for(const v of C){let states=new Map([[v,[]]]);for(const x of bad){let next=new Map;for(const [u,path] of states)for(const e of arcs(u))if(e.x===x&&id.get(e.t)===k&&!next.has(e.t))next.set(e.t,[...path,e.t]);states=next;if(!states.size)break}if(states.size){const [w,path]=states.entries().next().value;witness={start:dec(v),path:path.map(dec),end:dec(w)};break}}records.push({k,size:C.length,contaminated:!!witness,witness,representative:dec(C[0])})}
 let gates=[[1,0,25,10],[3,20,17,10],[5,30,29,10],[34,0,10,20],[36,10,22,20],[38,30,14,20]];
 let gateResults=[];for(const T of gates){let t=enc(T),live=new Set([t]),q=[t];for(let i=0;i<q.length;i++)for(const u of rev.get(q[i])||[])if(!live.has(u)){live.add(u);q.push(u)}
 let R=records.filter(r=>live.has(components[r.k][0]));let clean=R.filter(r=>!r.contaminated);gateResults.push({T,live:live.size,cyclic:R.length,clean:clean.length,cleanSizes:clean.map(r=>r.size),contaminated:R.length-clean.length,cleanStates:clean.reduce((z,r)=>z+r.size,0)});}
 // Exact forbidden factor ledger, every incoming port allowed.
 function ledger(g,word){let n=g?40:4;let A=Array.from({length:n},(_,i)=>g?i:10*(i%2)+20*Math.floor(i/2));let trace=[A];for(const y of word){let B=new Set;for(const s of A)for(let q=0;q<=18;q++)for(const [t,x] of one(g,s,q))if(x===y)B.add(t);A=[...B].sort((a,b)=>a-b);trace.push(A)}return trace}
 return {reachable:todo.length,edges:[...cache.values()].reduce((z,a)=>z+a.length,0),components:components.length,cyclic:records.length,contaminated:records.filter(r=>r.contaminated).length,clean:records.filter(r=>!r.contaminated).length,componentDetails:records,gateResults,flatLedger:ledger(0,bad),growthLedger:ledger(1,[0,1,12])}
}
const result=analyze();if(require.main===module)console.log(JSON.stringify(result,null,2));module.exports={analyze};
