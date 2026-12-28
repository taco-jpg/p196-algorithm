function analyze(I,H) {
"use strict";
const checks=[];
function assert(label,ok,evidence){checks.push({label,status:ok?"PASS":"FAIL",evidence});if(!ok){const e=new Error(label);e.analysisReport={status:"FAIL",checks};throw e;}}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=w=>w.join(",");
for(const [id,f] of Object.entries(I.files)){const got=H.textPin(f.raw);for(const k of ["bytes","sha256","git_blob"])assert(id+" "+k,got[k]===f.pin[k],{actual:got[k],expected:f.pin[k]});}
const X=JSON.parse(I.files.input.raw),R=JSON.parse(I.files.result.raw),P=JSON.parse(I.files.table_peer.raw);
assert("closed fixed table peer",P.status==="PASS_SOURCE_DATA_API_ONLY_UNCOMPILED",{binding:I.files.table_peer.pin.git_blob});
assert("old rows count",X.savedRows.length===233,{count:X.savedRows.length});
assert("new rows count",R.rows.length===256,{count:R.rows.length});
assert("root exact",eq(X.root,I.root)&&eq(R.root,I.root),{root:I.root});
const rows=new Map(),duplicateConsistent=[];
function add(row,origin,index){
 const k=key(row.target),old=rows.get(k);
 const ref={origin,row_index:index,source:origin==="new"?I.selected_new_source.git_blob:row.source||null,
  module:origin==="new"?"FourEarlierFirstIFocusedPredecessors":row.module||null,
  saved_container:origin==="new"?I.files.result.pin.git_blob:I.files.input.pin.git_blob};
 if(old){assert("duplicate saved row consistent "+k,eq(old.parents,row.predecessors),{old:old.refs,new:ref});old.refs.push(ref);duplicateConsistent.push(k);}
 else rows.set(k,{key:k,word:row.target,parents:row.predecessors,refs:[ref]});
}
X.savedRows.forEach((r,i)=>add(r,"old",i));R.rows.forEach((r,i)=>add(r,"new",i));
const closed=new Set(X.closedWords.map(key)),sharedTargets=new Set(X.shared.targets.map(key)),sharedFrontier=new Set(X.shared.frontier.map(key));
function boundary(k){
 if(closed.has(k))return "declared_closed";
 if(sharedTargets.has(k)&&sharedFrontier.has(k))return "shared_target_and_frontier";
 if(sharedTargets.has(k))return "shared_target";
 if(sharedFrontier.has(k))return "shared_frontier";
 if(!rows.has(k))return "missing_saved_row";
 return null;
}
const rootKey=key(I.root),queue=[rootKey],seen=new Set([rootKey]),distance=new Map([[rootKey,0]]),from=new Map(),expanded=new Map(),stops=new Map();
for(let pos=0;pos<queue.length;pos++){
 const k=queue[pos],stop=boundary(k);
 if(stop){stops.set(k,stop);continue;}
 const row=rows.get(k);expanded.set(k,row);
 if(row.parents.length===0)stops.set(k,"saved_empty_row");
 for(const w of row.parents){const c=key(w);if(!seen.has(c)){seen.add(c);queue.push(c);distance.set(c,distance.get(k)+1);from.set(c,k);}}
}
function word(k){return k.split(",").map(Number);}
function rootPath(k){const rev=[k];for(let n=k;from.has(n);){n=from.get(n);rev.push(n);}return rev.reverse();}
function edgeWitness(a,b){const row=expanded.get(a);assert("stored edge witness "+a+" -> "+b,!!row&&row.parents.some(w=>key(w)===b),{from:word(a),to:word(b)});return {from:word(a),to:word(b),row_refs:row.refs};}
function pathWitness(path){return path.slice(1).map((b,i)=>edgeWitness(path[i],b));}
let time=0;const index=new Map(),low=new Map(),stack=[],onStack=new Set(),components=[];
function strong(v){
 index.set(v,time);low.set(v,time++);stack.push(v);onStack.add(v);
 for(const w of expanded.get(v).parents.map(key).filter(k=>expanded.has(k))){
  if(!index.has(w)){strong(w);low.set(v,Math.min(low.get(v),low.get(w)));}
  else if(onStack.has(w))low.set(v,Math.min(low.get(v),index.get(w)));
 }
 if(low.get(v)===index.get(v)){const component=[];let w;do{w=stack.pop();onStack.delete(w);component.push(w);}while(w!==v);components.push(component.sort());}
}
for(const k of expanded.keys())if(!index.has(k))strong(k);
function cycleIn(component){
 const set=new Set(component),s=component[0],inside=expanded.get(s).parents.map(key).filter(k=>set.has(k)).sort();
 if(inside.includes(s))return [s,s];
 const first=inside[0],q=[first],vis=new Set([first]),prev=new Map();
 for(let p=0;p<q.length&&!vis.has(s);p++){
  for(const n of expanded.get(q[p]).parents.map(key).filter(k=>set.has(k)).sort())if(!vis.has(n)){vis.add(n);prev.set(n,q[p]);q.push(n);}
 }
 assert("SCC cycle return path exists "+s,vis.has(s),{component:component.map(word)});
 const path=[s];for(let n=s;n!==first;){n=prev.get(n);path.push(n);}path.reverse();
 return [s,...path];
}
const cyclic=components.filter(c=>c.length>1||expanded.get(c[0]).parents.some(w=>key(w)===c[0]));
const cycles=cyclic.map((c,i)=>{
 const path=cycleIn(c),inlet=rootPath(path[0]);
 return {id:i+1,scc_size:c.length,scc_words:c.map(word),cycle:path.map(word),cycle_edges:pathWitness(path),
 root_path:inlet.map(word),root_path_edges:pathWitness(inlet),
 qualification:"A cycle in the saved finite-prefix overapproximation. This does not assert a full admissible array or actual numerical orbit."};
});
const heights=new Map();
for(const [k,row] of expanded)if(row.parents.length===0)heights.set(k,0);
let changed=true;
while(changed){changed=false;for(const [k,row]of expanded)if(!heights.has(k)&&row.parents.every(w=>heights.has(key(w)))){
 heights.set(k,1+Math.max(...row.parents.map(w=>heights.get(key(w)))));changed=true;
}}
for(const [k,h]of heights){
 const row=expanded.get(k),expected=row.parents.length===0?0:1+Math.max(...row.parents.map(w=>heights.get(key(w))));
 assert("saved empty-tree height "+k,h===expected,{word:row.word,height:h});
}
const boundarySteps=new Map(Array.from(stops.keys(),k=>[k,0]));
changed=true;while(changed){changed=false;for(const [k,row]of expanded)if(!boundarySteps.has(k)&&row.parents.every(w=>boundarySteps.has(key(w)))){
 boundarySteps.set(k,1+Math.max(...row.parents.map(w=>boundarySteps.get(key(w)))));changed=true;
}}
const stopGroups={};
for(const [k,reason]of stops){if(!stopGroups[reason])stopGroups[reason]=[];stopGroups[reason].push({word:word(k),distance:distance.get(k),root_path:rootPath(k).map(word),held_row:rows.has(k)});}
for(const xs of Object.values(stopGroups))xs.sort((a,b)=>a.distance-b.distance||key(a.word).localeCompare(key(b.word)));
const open=stopGroups.missing_saved_row||[],reportedPending=new Set(R.pending.map(x=>key(x.word)));
assert("reachable missing rows contained in saved pending frontier",open.every(x=>reportedPending.has(key(x.word))),{missing:open.length,pending:R.pending.length,outside:open.filter(x=>!reportedPending.has(key(x.word))).map(x=>x.word)});
const graphEdges=Array.from(expanded.values()).reduce((n,r)=>n+r.parents.length,0);
const result={
 schema:"verification387-first-I-saved-edge-analysis-report-v1",status:"SAVED_EDGE_ANALYSIS_COMPLETE_SOURCE_ONLY",
 reviewer:387,root_claim:I.root_claim,root:I.root,
 summary:{checks:checks.length,available_old_rows:X.savedRows.length,available_new_rows:R.rows.length,available_unique_rows:rows.size,
 consistent_duplicates:duplicateConsistent.length,reachable_words:seen.size,expanded_rows:expanded.size,saved_edges:graphEdges,
 stop_counts:Object.fromEntries(Object.entries(stopGroups).map(([k,v])=>[k,v.length])),
 strongly_connected_components:components.length,cyclic_components:cycles.length,
 cyclic_words:cyclic.reduce((n,c)=>n+c.length,0),finite_empty_tree_rows:heights.size,
 root_empty_tree_height:heights.has(rootKey)?heights.get(rootKey):null,
 root_finite_steps_to_any_stopping_boundary:boundarySteps.has(rootKey)?boundarySteps.get(rootKey):null,
 saved_pending_count:R.pending.length,unreached_saved_pending:R.pending.filter(x=>!seen.has(key(x.word))).length,
 inverse_execution:0,explorer_execution:0,builder_execution:0,old_review_replay:0,native:0,host:0},
 checks,cycles,stops:stopGroups,
 finite_empty_tree_heights:Array.from(heights,([k,height])=>({word:word(k),height,row_refs:expanded.get(k).refs})),
 expanded_rows:Array.from(expanded.values(),r=>({word:r.word,parents:r.parents,row_refs:r.refs,root_distance:distance.get(r.key),
  saved_empty_tree_height:heights.has(r.key)?heights.get(r.key):null})),
 provenance:{frozen_input:I.files.input.pin,saved_result:I.files.result.pin,fixed_table_peer:I.files.table_peer.pin},
 qualifications:{
  scope:I.scope,
  rank_metadata_used_only_as_stop_boundary:true,
  no_boundary_numerical_ranks_invented:true,
  empty_tree_height_is_saved_edge_property_not_new_Lean_certificate:true,
  actual_orbit_realization:false,
  prefix_cycle_does_not_prove_actual_orbit_cycle:true,
  inverse_relations_native_pending:true,
  global_first_I_exclusion:false,
  no_source_changes:true
 }
};
return result;
}
