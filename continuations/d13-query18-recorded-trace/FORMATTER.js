function extractRecordedQuery18SharedStencilProof(raw, hash){
"use strict";
if(hash(raw)!=="d0e60634fe4d0b2eb808237b3cc23de811edc3b0413c891811084030adf45821")throw Error("original joint result pin");
const q=JSON.parse(raw),start=Date.now();if(q.status!=="UNSAT_FINITE_SEARCH_PENDING_LEAN"||q.nodes.length!==191||q.cutoff!==null||q.witness!==null)throw Error("exact recorded UNSAT tree");
const tables={low:[],high:[],even:[],odd:[]};for(let a=0;a<=18;a++)for(let k=0;k<=1;k++){tables.low.push([a,k,Math.floor((a+k)/10)]);tables.high.push([a,k,Math.floor((a+k)/10)]);for(let h=0;h<=1;h++){tables.odd.push([a,k,h,(a+k)%10+(a+h)%10]);for(let n=0;n<=18;n++)tables.even.push([a,k,n,h,(a+k)%10+(n+h)%10]);}}
const initial=q.vars.map((v,i)=>q.initial[i].value===undefined?(1<<(v.max+1))-1:1<<q.initial[i].value);
const records=q.vars.map((v,i)=>({id:i,kind:"initial",variable:i,mask:initial[i],reason:q.initial[i]}));
const incidence=q.vars.map(()=>[]);q.constraints.forEach((c,j)=>c.vars.forEach(v=>incidence[v].push(j)));
const outputNodes=[],postDomains=[],postProofs=[];let scans=0,tests=0,reductions=0;
for(const saved of q.nodes){
 if(saved.id!==outputNodes.length||saved.status!=="UNSAT")throw Error("node order/status");
 const ds=saved.parent===null?initial.slice():postDomains[saved.parent].slice(),ps=saved.parent===null?q.vars.map((_,i)=>i):postProofs[saved.parent].slice();
 const node={id:saved.id,parent:saved.parent,decision:null,reductions:[],split:null,empty:null};
 if(saved.parent!==null){const p=q.nodes[saved.parent],d=saved.decision;if(!p.split||p.split.variable!==d.variable||!p.split.values.includes(d.value))throw Error("recorded child mismatch");const r={id:records.length,kind:"decision",node:saved.id,variable:d.variable,value:d.value,mask:1<<d.value,parent_proof:ps[d.variable]};records.push(r);node.decision=r.id;ds[d.variable]=r.mask;ps[d.variable]=r.id;}
 const queue=q.constraints.map((_,i)=>i),queued=q.constraints.map(()=>true);let empty=null;const rootTrace=[];
 for(let at=0;at<queue.length;at++){
  if(Date.now()-start>30000||tests>30000000)throw Error("certificate extraction bound");
  const j=queue[at],c=q.constraints[j];queued[j]=false;scans++;const before=c.vars.map(v=>ds[v]),beforeProofs=c.vars.map(v=>ps[v]),support=c.vars.map(()=>0);
  for(const row of tables[c.type]){tests++;if(row.every((x,k)=>(before[k]&(1<<x))!==0))row.forEach((x,k)=>support[k]|=1<<x);}
  for(let k=0;k<c.vars.length;k++){const v=c.vars[k],next=ds[v]&support[k];if(next!==ds[v]){
   const rec={id:records.length,kind:"reduction",node:saved.id,constraint:j,slot:k,variable:v,before:ds[v],after:next,premises:before,premise_proofs:beforeProofs};
   records.push(rec);node.reductions.push(rec.id);reductions++;if(saved.id===0)rootTrace.push({constraint:j,variable:v,before:ds[v],after:next,premises:before});
   ds[v]=next;ps[v]=rec.id;
   if(next===0){empty={constraint:j,variable:v,before};node.empty={...empty,proof:rec.id};break;}
   for(const n of incidence[v])if(!queued[n]){queued[n]=true;queue.push(n);}
  }}if(empty)break;
 }
 if(node.reductions.length!==saved.reductions)throw Error("recorded reduction count "+saved.id);
 if(saved.id===0&&JSON.stringify(rootTrace)!==JSON.stringify(saved.trace))throw Error("original root trace changed");
 if(saved.empty){if(JSON.stringify(empty)!==JSON.stringify(saved.empty))throw Error("recorded leaf mismatch "+saved.id);}
 else{if(empty||!saved.split)throw Error("recorded split unavailable");const mask=saved.split.values.reduce((m,v)=>m|(1<<v),0);if(ds[saved.split.variable]!==mask)throw Error("recorded split not exhaustive");node.split={...saved.split,proof:ps[saved.split.variable],children:saved.children.map(c=>c.node)};if(saved.children.length!==saved.split.values.length||saved.children.some(c=>c.status!=="UNSAT"))throw Error("recorded child cover");for(let j=0;j<saved.children.length;j++){const c=q.nodes[saved.children[j].node];if(c.parent!==saved.id||c.decision.variable!==saved.split.variable||c.decision.value!==saved.split.values[j])throw Error("ordered child cover");}}
 outputNodes.push(node);postDomains.push(ds);postProofs.push(ps);
}
if(reductions!==q.counts.reductions||scans!==q.counts.scans||tests!==q.counts.tuple_tests)throw Error("original complete counts mismatch");
const needed=new Set();function mark(id){if(needed.has(id))return;needed.add(id);const r=records[id];if(r.kind==="reduction")r.premise_proofs.forEach(mark);if(r.kind==="decision")mark(r.parent_proof);}
for(const n of outputNodes)mark(n.empty?n.empty.proof:n.split.proof);
return{schema:"p196-query18-joint18-recorded-proof-certificate-v1",status:"RECORDED_TREE_TRANSCRIBED_PENDING_LEAN",original_result_sha256:hash(raw),vars:q.vars,observed:q.observed,required_laws:q.required_laws,constraints:q.constraints,records,nodes:outputNodes,needed_records:[...needed].sort((a,b)=>a-b),counts:{nodes:outputNodes.length,records:records.length,reductions,needed:needed.size,needed_reductions:records.filter(r=>needed.has(r.id)&&r.kind==="reduction").length,needed_initial:records.filter(r=>needed.has(r.id)&&r.kind==="initial").length,scans,tuple_tests:tests},resources:{elapsed_ms:Date.now()-start,max_ms:30000,max_tuple_tests:30000000},operations:{new_searches:0,new_branches:0,new_graph_queries:0,recorded_nodes_checked:191,Lean_calls:0},physical_realization_claimed:false,Lean_verified:false};
}