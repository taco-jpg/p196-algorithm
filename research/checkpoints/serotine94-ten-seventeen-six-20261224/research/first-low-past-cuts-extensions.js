// Only A6313101614; prior paths in ec9bf65172924dbf16d0d460a6b91990f8801643.
export function extendPredecessorColumn(ROOT) {
"use strict";
// Extend only the selected A6313101614 root by one physical column.
// Every stored input low/high cut and every actual edge clock is retained.
// The oldest row is R: no additional incoming edge is assumed.
function lowAfter(q){let l=0;for(const a of q)l=Math.floor((a+l)/10);return l;}
function highBefore(q,inlet){let h=inlet;for(let i=q.length-1;i>=0;i--)h=Math.floor((q[i]+h)/10);return h;}
const root=ROOT,originals=root.levels.find(l=>l.depth===5).paths,results=[];
for(let pathIndex=0;pathIndex<originals.length;pathIndex++){
 const p=originals[pathIndex];
 const chain=[...p.path].reverse().map((e,i)=>({name:["R","S","T","U","X"][i],q:e.q,low:e.low6,high:e.reflected6,g:e.g}));
 chain.push({name:"A",q:root.root.q,low:lowAfter(root.root.q),high:root.root.reflected6,g:0});
 for(const n of chain)if(n.low!==lowAfter(n.q)||n.g!==highBefore(n.q,n.high))throw Error("Saved carry mismatch");
 const extensions=[];
 function forward(j,values,inlets){
  if(j===chain.length-1){extensions.push({values,inlets,lowNext:values.map((v,k)=>Math.floor((v+chain[k].low)/10))});return;}
  const n=chain[j],m=chain[j+1],v=values[j],u=inlets[j];
  const next=n.g===0?(v+n.low)%10+(v+u)%10:(v+n.low)%10+(n.q[5]+n.high)%10;
  for(let h=0;h<=1;h++)if(Math.floor((next+h)/10)===m.high)forward(j+1,[...values,next],[...inlets,h]);
 }
 for(let a=0;a<19;a++)for(let u=0;u<=1;u++)if(Math.floor((a+u)/10)===chain[0].high)forward(0,[a],[u]);
 results.push({pathIndex,chain,extensions});
}
return {status:"NECESSARY_SAME_HISTORY_SINGLE_COLUMN_ONLY",coordinate:6,root:root.root,
 existingIncomingEdges:5,results};

}
export function retainExistingTailCuts(PREDECESSORS) {
"use strict";
// Retain the existing one-column predecessor extension, then impose only
// the already supplied A->B->C->D->E->F->Q edges and C47 low-future cuts.
// No Q->future edge or new earlier predecessor is searched.
function lowAfter(q){let l=0;for(const a of q)l=Math.floor((a+l)/10);return l;}
function highBefore(q,inlet){let h=inlet;for(let i=q.length-1;i>=0;i--)h=Math.floor((q[i]+h)/10);return h;}
const results=[];
for(const path of PREDECESSORS.results){
 const extensions=[];
 for(const past of path.extensions)for(const[s,t]of[[0,0],[0,1],[1,0]])for(let e=0;e<2;e++)for(let f=0;f<2;f++)for(let qh=0;qh<2;qh++){
  const d5=8+s,e5=(d5+1)%10+(d5+t)%10,w=Math.floor((e5+e)/10);
  const f5=(e5+1)%10+w,z=Math.floor((f5+f)/10),q5=f5%10+(f5+f)%10;
  const tail=[
   {name:"B",q:[12,7,7,2,14,9],high:0,g:1},
   {name:"C",q:[3,10,14,9,7,4],high:s,g:0},
   {name:"D",q:[7,1,9,9,15,d5],high:t,g:0},
   {name:"E",q:[14,3,9,9,10,e5],high:e,g:1},
   {name:"F",q:[5,8,13,9,0,f5],high:f,g:0},
   {name:"Q",q:[10,17,6,9,1+z,q5],high:qh,g:1}
  ].map(n=>({...n,low:lowAfter(n.q)}));
  for(const n of tail)if(highBefore(n.q,n.high)!==n.g)throw Error("Tail carry mismatch");
  const chain=[...path.chain,...tail];
  function forward(j,values,inlets){
   if(j===chain.length-1){extensions.push({tailHigh6:[s,t,e,f,qh],tailFifth:[d5,e5,f5,q5],Q4:1+z,values,inlets,lowNext:values.map((v,k)=>Math.floor((v+chain[k].low)/10))});return;}
   const n=chain[j],m=chain[j+1],v=values[j],u=inlets[j];
   const value=n.g===0?(v+n.low)%10+(v+u)%10:(v+n.low)%10+(n.q[5]+n.high)%10;
   for(let next=0;next<2;next++)if(Math.floor((value+next)/10)===m.high)forward(j+1,[...values,value],[...inlets,next]);
  }
  forward(5,past.values,past.inlets);
 }
 results.push({pathIndex:path.pathIndex,chain:path.chain,extensions});
}
return {status:"NECESSARY_SAME_ELEVEN_EDGES_SINGLE_COLUMN_ONLY",coordinate:6,
 root:PREDECESSORS.root,results};

}
