function reviewOneRootSavedLineage(input,H){
"use strict";
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),J=JSON.stringify,checks=[];
function ck(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error("Saved-lineage check failed: "+id);}
const D=input.selection.value,P=input.parent.value,F=input.projection.value;
const early=new Map(P.early_stages.map(s=>[s.phase,s])),common=new Map(P.common_stages.map(s=>[s.phase,s]));
ck("join36-projection-exact",eq(D.join36,F.join36));
ck("join45-projection-exact",eq(D.join45,F.join45));
ck("join36-total",D.join36.length===early.get(36).states.length&&D.join36.length===common.get(36).states.length);
const inverse=new Map(),join36=[];
for(let i=0;i<D.join36.length;i++){
 const j=D.join36[i],ok=Number.isInteger(j)&&j>=0&&j<common.get(36).states.length&&!inverse.has(j)&&eq(early.get(36).states[i],common.get(36).states[j]);
 ck("join36-row:"+i,ok);inverse.set(j,i);join36.push({early_index:i,common_index:j,row:early.get(36).states[i]});
}
ck("join45-total",D.join45.length===common.get(45).states.length);
const branches={A:new Map(P.twelve_fourteen_branch.map(s=>[s.phase,s])),B:new Map(P.other45_branch.map(s=>[s.phase,s]))},seen45={A:new Set(),B:new Set()},join45=[];
for(let i=0;i<D.join45.length;i++){
 const j=D.join45[i],b=branches[j.branch],ok=!!b&&Number.isInteger(j.index)&&j.index>=0&&j.index<b.get(45).states.length&&!seen45[j.branch].has(j.index)&&eq(common.get(45).states[i],b.get(45).states[j.index]);
 ck("join45-row:"+i,ok);seen45[j.branch].add(j.index);join45.push({common_index:i,branch:j.branch,branch_index:j.index,row:common.get(45).states[i]});
}
ck("join45-exhaustive-partition",seen45.A.size===branches.A.get(45).states.length&&seen45.B.size===branches.B.get(45).states.length);
function parentStage(phase,tag){if(tag==="A"||tag==="B")return branches[tag].get(phase);return phase<=36?early.get(phase):common.get(phase);}
function normalizeEdge(stage,e,tag){
 if(tag==="common"&&stage===37){ck("edge37-original-source-mapped:"+e[0],inverse.has(e[0]));return[inverse.get(e[0]),e[1],e[2]];}return e;
}
const completeNodes=[],edgeStages=[];
function checkLevel(l,tag){
 const p=parentStage(l.phase,tag),keys=new Set();
 for(const n of l.nodes){
  const key=n.index+"/"+n.carry;
  ck("node:"+tag+"/"+l.phase+"/"+key,(n.carry===0||n.carry===1)&&!keys.has(key)&&Number.isInteger(n.index)&&n.index>=0&&n.index<p.states.length&&eq(n.row,p.states[n.index]));
  keys.add(key);completeNodes.push({tag,phase:l.phase,...n,parent_stage:tag==="common"?(l.phase<=36?"early_stages":"common_stages"):(tag==="A"?"twelve_fourteen_branch":"other45_branch")});
 }
 return keys;
}
function checkEdges(before,after,tag,beforeKeys,afterKeys){
 const single=before.phase===22,step=after.phase-before.phase;
 ck("edge-phase-gap:"+tag+"/"+before.phase,step===(single?1:2));
 const seen=new Set(),targets=new Set(),witnesses=[];
 const mid=parentStage(before.phase+1,tag),dst=parentStage(after.phase,tag);
 for(let i=0;i<after.edges.length;i++){
  const e=after.edges[i],key=J(e),source=e.source+"/"+e.carry,target=e.target+"/"+e.following;
  ck("selected-edge-shape:"+tag+"/"+after.phase+"/"+i,!seen.has(key)&&beforeKeys.has(source)&&afterKeys.has(target)&&(e.carry===0||e.carry===1)&&(e.following===0||e.following===1));
  seen.add(key);targets.add(target);
  if(single){
   const raw=dst.edges[e.original_edge];
   ck("single-original-edge:"+tag+"/"+i,Number.isInteger(e.original_edge)&&eq(raw,[e.source,e.carry,e.target]));
   witnesses.push({selected:e,original_edge:raw,source_key:source,target_key:target});
  }else{
   const raw1=mid.edges[e.first_edge],raw2=dst.edges[e.second_edge],a=normalizeEdge(before.phase+1,raw1,tag),b=normalizeEdge(after.phase,raw2,tag);
   ck("two-original-edges:"+tag+"/"+after.phase+"/"+i,Number.isInteger(e.first_edge)&&Number.isInteger(e.second_edge)&&(e.middle_carry===0||e.middle_carry===1)&&eq(a,[e.source,e.carry,e.middle])&&eq(b,[e.middle,e.middle_carry,e.target]));
   ck("middle-row:"+tag+"/"+after.phase+"/"+i,Number.isInteger(e.middle)&&e.middle>=0&&e.middle<mid.states.length);
   witnesses.push({selected:e,first_original_edge:raw1,second_original_edge:raw2,...(!eq(raw2,b)?{second_normalized_edge:b}:{}),source_key:source,middle_row_pin:H.pin(J(mid.states[e.middle])),target_key:target});
  }
 }
 ck("all-targets-materialized:"+tag+"/"+after.phase,targets.size===afterKeys.size&&[...afterKeys].every(k=>targets.has(k)));
 edgeStages.push({tag,source_phase:before.phase,target_phase:after.phase,count:witnesses.length,complete_edge_witnesses:witnesses});
}
const seqs={common:D.common,A:D.branches.A,B:D.branches.B};
for(const[tag,seq]of Object.entries(seqs)){
 const maps=seq.map(l=>checkLevel(l,tag));
 for(let i=1;i<seq.length;i++)checkEdges(seq[i-1],seq[i],tag,maps[i-1],maps[i]);
}
const common45=D.common.at(-1),joinedExpected={A:[],B:[]};
for(const n of common45.nodes){
 const j=D.join45[n.index];joinedExpected[j.branch].push({index:j.index,carry:n.carry,row:n.row});
}
ck("A45-selected-join",eq(joinedExpected.A,D.branches.A[0].nodes));
ck("B45-selected-join",eq(joinedExpected.B,D.branches.B[0].nodes));
ck("A-empty-every-level",D.branches.A.every(l=>l.nodes.length===0&&l.edges.length===0));
ck("both-empty53",D.branches.A.at(-1).nodes.length===0&&D.branches.B.at(-1).nodes.length===0);
const oldrowSets=new Map();
for(const s of [...P.early_stages,...P.common_stages,...P.twelve_fourteen_branch,...P.other45_branch]){
 if(!oldrowSets.has(s.phase))oldrowSets.set(s.phase,new Set());
 for(const q of s.states)oldrowSets.get(s.phase).add(J(q));
}
const lowRecords=[],lowSeen=new Set();
for(const r of D.low_carry_records){
 const key=r.phase+"|"+J(r.row);
 ck("retained-low-record:"+key,!lowSeen.has(key)&&oldrowSets.get(r.phase)?.has(J(r.row))&&(r.left_low===0||r.left_low===1)&&(r.low_exit===0||r.low_exit===1));
 lowSeen.add(key);lowRecords.push(r);
}
const counts={common_nodes:D.common.reduce((a,l)=>a+l.nodes.length,0),common_edges:D.common.reduce((a,l)=>a+l.edges.length,0),first_empty_common:D.common.find(l=>l.nodes.length===0)?.phase??null,branch_nodes:{A:D.branches.A.reduce((a,l)=>a+l.nodes.length,0),B:D.branches.B.reduce((a,l)=>a+l.nodes.length,0)},additional_low_records:lowRecords.length};
ck("counts-exact",eq(counts,D.counts)&&eq(counts,input.receipt.value.counts));
ck("5604-selected-edges",edgeStages.reduce((a,s)=>a+s.count,0)===5604&&input.receipt.value.total_saved_selected_edges===5604);
ck("266-low-records",lowRecords.length===266);
return{schema:"p196-one-root-finite34-independent-saved-lineage-v1",status:"PASS_SAVED_RECORD_COMPARISON_NO_MODEL_REPLAY",inputs:{selection:input.selection.pin,original:input.parent.pin,filter_projection:input.projection.pin,unread_full_filter:F.source,selector:input.selector.pin,boundary:input.boundary.pin,execution:input.receipt.pin},counts,checks,join36,join45,complete_nodes:completeNodes,edge_stages:edgeStages,retained_low_records:lowRecords,qualifications:["The 10,690,496-byte earlier filter was not independently re-fetched; two attempted source reads returned Transport closed. The exact direct-field projection was fully authenticated instead.","All projection joins were independently checked against the completely hash-checked original 6c3bf JSON arrays.","No original selector, transition model, compatibility formula, arithmetic table, or Lean kernel was executed. Stored low-exit values were checked for identity, row origin, uniqueness, and bit bounds only.","Selected edge inclusion and node materialization are checked. Universal exclusion/completeness is expressed by the uninvoked Lean finite certificates; this review does not replace their future kernel verification."]};
}
