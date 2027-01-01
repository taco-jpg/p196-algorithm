// Explicit all-width F-image counterfamilies; direct integer controls.
function witnessFamilies(){
 const gs=[0,1,0,1,0],init=[0,11,0,11,0],bad=[0,0,1,2,18];
 const heads=[[17,5,0],[8,13,5],[17,6,11],[8,14,8],[17,8,17],[8,16,16],[17,13,14],[8,12,9]];
 const gates=[[1,0,25,10],[3,20,17,10],[5,30,29,10],[34,0,10,20],[36,10,22,20],[38,30,14,20]];
 const enc=a=>a.reduce((s,x)=>40*s+x,0),dec=n=>{let a=[];for(let i=0;i<5;i++){a.unshift(n%40);n=Math.floor(n/40)}return a};
 const one=(g,s,q)=>{let l=Math.floor(s/20),h=Math.floor(s/10)%2,d=s%10,out=[];for(let b=0;b<2;b++)if(Math.floor((q+b)/10)===h){let u=(q+l)%10,v=(q+b)%10;out.push([20*Math.floor((q+l)/10)+10*b+(g?v:0),u+(g?d:v)])}return out};
 const cache=new Map;
 function arcs(id,first=false){if(!first&&cache.has(id))return cache.get(id);const a=dec(id),out=[];function rec(i,qs,ns){const q=qs.at(-1);if(i===5){out.push({from:id,t:enc(ns),qs});return}if(first&&q===0)return;for(const [t,y] of one(gs[i],a[i],q))rec(i+1,[...qs,y],[...ns,t])}for(let q=0;q<=18;q++)rec(0,[q],[]);if(!first)cache.set(id,out);return out}
 const start=enc(init);
 function path(starts,targets){
   const par=new Map,queue=[];for(const v of starts)if(!par.has(v)){par.set(v,null);queue.push(v)}
   for(let i=0;i<queue.length;i++){const v=queue[i];if(targets.has(v)){let w=[],u=v;while(par.get(u)){let e=par.get(u);w.push(e);u=e.from}return {start:u,end:v,edges:w.reverse()}}for(const e of arcs(v))if(!par.has(e.t)){par.set(e.t,e);queue.push(e.t)}}
   throw Error("no path")
 }
 function headPaths(p){
   let M=new Map([[start,[]]]);for(let k=0;k<3;k++){let N=new Map;for(const [s,w] of M)for(const e of arcs(s,k===0))if(e.qs.slice(1).every((q,j)=>q===heads[(2*p+j)%8][k])&&!N.has(e.t))N.set(e.t,[...w,e]);M=N}return M
 }
 const factorStates=[[0,24,0,31,0],[0,0,0,20,0],[0,0,0,0,0],[10,1,0,2,10],[20,13,10,7,10],[10,28,20,2,10]].map(enc);
 const factorEdges=bad.map((q,i)=>{let e=arcs(factorStates[i]).find(e=>e.qs[1]===q&&e.t===factorStates[i+1]);if(!e)throw Error("bad witness");return e});
 const headAttach=heads.filter((_,i)=>i%2===0).map((_,p)=>{let M=headPaths(p),P=path([...M.keys()],new Set([factorStates[0]]));return [...M.get(P.start),...P.edges]});
 const fold=n=>{let s=String(n),pairs=[];for(let i=0;i<Math.floor(s.length/2);i++)pairs.push(+s[i]+ +s[s.length-1-i]);return {pairs,center:s.length%2?+s[Math.floor(s.length/2)]:null}};
 const realize=q=>BigInt(q.map(x=>Math.min(x,9)).join("")+q.map(x=>x-Math.min(x,9)).reverse().join(""));
 const reverse=n=>BigInt(String(n).split("").reverse().join(""));
 let records=[],integerClocks=0,portChecks=0;
 for(const T of gates){
   const ends=new Set([enc([0,...T]),enc([30,...T])]),P=path([factorStates.at(-1)],ends),root=P.end;
   // A positive closed walk in the full five-clock graph at the same actual terminal.
   let L=path([root],new Set([factorStates[0]]));let R=path([factorStates.at(-1)],new Set([root]));const loop=[...L.edges,...factorEdges,...R.edges];
   if(!loop.length||loop[0].from!==root||loop.at(-1).t!==root)throw Error("bad loop");
   for(let phase=0;phase<4;phase++){
     const base=[...headAttach[phase],...factorEdges,...P.edges];if(base.at(-1).t!==root)throw Error("bad base");
     const offset=headAttach[phase].length;
     // Use >=1 loop so the first forbidden factor always lies strictly before the final pair.
     const checks=[];
     for(let k of [1,2,3,5,8]){
       const edges=[...base,...Array.from({length:k},()=>loop).flat()];
       let cur=start;for(let e of edges){if(e.from!==cur||!arcs(cur,cur===start&&e===edges[0]).some(a=>a.t===e.t&&a.qs.join()===e.qs.join()))throw Error("port check");cur=e.t;portChecks++}
       let n=realize(edges.map(e=>e.qs[0])),seed=String(n),rows=[];
       for(let j=0;j<=5;j++){
         const z=fold(n),want=edges.map(e=>e.qs[j]);
         if(z.pairs.slice(0,want.length).join()!==want.join()||z.pairs.length!==want.length+(j>=4?1:0))throw Error("fold mismatch");
         if(j>=1&&n===reverse(n))throw Error("palindrome");
         if(j===1){if(z.pairs.slice(offset,offset+5).join()!==bad.join()||offset+5>=z.pairs.length)throw Error("factor not internal")}
         rows.push({width:String(n).length,center:z.center,head:z.pairs.slice(0,3),last:z.pairs.at(-1)});
         if(j<5){const next=n+reverse(n);if(String(next).length-String(n).length!==gs[j])throw Error("wrong real growth");n=next;integerClocks++}
       }
       checks.push({k,seed,targetWidth:rows[1].width,rows});
     }
     records.push({gate:T,phase,root:dec(root),factorOffset:offset,base:base.map(e=>({from:dec(e.from),to:dec(e.t),rows:e.qs})),loop:loop.map(e=>({from:dec(e.from),to:dec(e.t),rows:e.qs})),checks});
   }
 }
 return {families:records.length,integerClocks,portChecks,records}
}
if(require.main===module)console.log(JSON.stringify(witnessFamilies(),null,2));module.exports={witnessFamilies};
