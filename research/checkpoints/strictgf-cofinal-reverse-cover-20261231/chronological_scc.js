// Exact five-clock F GF GF graph, with real previous F start and terminal.
// All ordinary port transitions, no width cutoff. Not Lean kernel verified.
function chronologicalSCC(){
 const gs=[0,1,0,1,0],init=[0,11,0,11,0],bad=[0,0,1,2,18],F=[0,10,20,30],G=Array.from({length:40},(_,i)=>i);
 const gates=[[1,0,25,10],[3,20,17,10],[5,30,29,10],[34,0,10,20],[36,10,22,20],[38,30,14,20]];
 const enc=a=>a.reduce((s,x)=>40*s+x,0),dec=n=>{let a=[];for(let i=0;i<5;i++){a.unshift(n%40);n=Math.floor(n/40)}return a};
 const one=(g,s,q)=>{let l=Math.floor(s/20),h=Math.floor(s/10)%2,d=s%10,out=[];for(let b=0;b<2;b++)if(Math.floor((q+b)/10)===h){let u=(q+l)%10,v=(q+b)%10;out.push([20*Math.floor((q+l)/10)+10*b+(g?v:0),u+(g?d:v)])}return out};
 const cache=new Map;
 function arcs(id,first=false){if(!first&&cache.has(id))return cache.get(id);const a=dec(id),out=[];function rec(i,qs,ns){const q=qs.at(-1);if(i===5){out.push([enc(ns),qs[1]]);return}if(first&&q===0)return;for(const [t,y] of one(gs[i],a[i],q))rec(i+1,[...qs,y],[...ns,t])}for(let q=0;q<=18;q++)rec(0,[q],[]);if(!first)cache.set(id,out);return out}
 const start=enc(init),first=arcs(start,true),todo=[...new Set(first.map(e=>e[0]))],seen=new Set(todo);for(let i=0;i<todo.length;i++)for(const [t] of arcs(todo[i]))if(!seen.has(t)){seen.add(t);todo.push(t)}
 const rev=new Map;for(const v of todo)for(const [t] of arcs(v)){if(!rev.has(t))rev.set(t,[]);rev.get(t).push(v)}
 let visited=new Set,order=[];for(const v of todo){if(visited.has(v))continue;visited.add(v);const stack=[[v,0]];while(stack.length){let f=stack.at(-1),es=arcs(f[0]);if(f[1]===es.length){order.push(f[0]);stack.pop();continue}let w=es[f[1]++][0];if(!visited.has(w)){visited.add(w);stack.push([w,0])}}}
 let id=new Map,components=[];for(let j=order.length-1;j>=0;j--){const v=order[j];if(id.has(v))continue;let k=components.length,q=[v];id.set(v,k);for(let i=0;i<q.length;i++)for(const u of rev.get(q[i])||[])if(!id.has(u)){id.set(u,k);q.push(u)}components.push(q)}
 let records=[];for(let k=0;k<components.length;k++){let C=components[k],cyclic=C.length>1||arcs(C[0]).some(e=>e[0]===C[0]);if(!cyclic)continue;let witness=null;for(const v of C){let states=new Map([[v,[]]]);for(const x of bad){let next=new Map;for(const [u,path] of states)for(const [t,y] of arcs(u))if(y===x&&id.get(t)===k&&!next.has(t))next.set(t,[...path,t]);states=next;if(!states.size)break}if(states.size){const [w,path]=states.entries().next().value;witness={start:dec(v),path:path.map(dec),end:dec(w)};break}}records.push({k,size:C.length,contaminated:!!witness,witness,representative:dec(C[0])})}
 function terminal(T){const [g0,f1,g2,f3]=T;const l=s=>Math.floor(s/20),h=s=>Math.floor(s/10)%2,p=s=>s%10;if(l(g0)!==h(g0))return null;const c=p(g0);if(Math.floor((2*c+l(f1))/10)!==h(f1))return null;const d=(2*c+l(f1))%10;if(Math.floor((2*d+l(g2))/10)!==h(g2))return null;const z=p(g2)+(2*d+l(g2))%10;return one(0,f3,z).filter(([t])=>l(t)===h(t)).map(([,a])=>a)}
 let gateResults=[];for(const T of gates){const a=terminal(T);let roots=[enc([0,...T]),enc([30,...T])].filter(v=>seen.has(v));let live=new Set(roots),q=[...roots];for(let i=0;i<q.length;i++)for(const u of rev.get(q[i])||[])if(!live.has(u)){live.add(u);q.push(u)}
 let R=records.filter(r=>live.has(components[r.k][0]));let clean=R.filter(r=>!r.contaminated);gateResults.push({T,terminalOutputs:a,roots:roots.map(dec),live:live.size,cyclic:R.length,clean:clean.length,cleanSizes:clean.map(r=>r.size),contaminated:R.length-clean.length,cleanStates:clean.reduce((z,r)=>z+r.size,0)});}
 // Independent exact ledger of all possible ordinary GF factor paths.
 let A=G.flatMap(g=>F.map(f=>[g,f])),trace=[A.length];for(const y of bad){let B=new Map;for(const [g,f] of A)for(let q=0;q<=18;q++)for(const [g1,x] of one(1,g,q))for(const [f1,z] of one(0,f,x))if(z===y)B.set(g1*40+f1,[g1,f1]);A=[...B.values()];trace.push(A.length)}
 return {reachable:todo.length,edges:[...cache.values()].reduce((z,a)=>z+a.length,0),components:components.length,cyclic:records.length,contaminated:records.filter(r=>r.contaminated).length,clean:records.filter(r=>!r.contaminated).length,componentDetails:records,gateResults,GFfactorLedger:trace}
}
if(require.main===module)console.log(JSON.stringify(chronologicalSCC(),null,2));module.exports={chronologicalSCC};
