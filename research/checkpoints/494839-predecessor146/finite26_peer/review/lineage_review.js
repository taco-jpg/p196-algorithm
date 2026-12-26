function reviewFinite26Lineage(input,H){
 const checks=[],edges=[],nodes=[],joins=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),samePin=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 function ck(id,p,details){checks.push({id,pass:!!p,...(details===undefined?{}:{details})});if(!p)throw Error(id);}
 const d=input.original.value,s=input.selection.value,p=input.joinProjection.value,b=input.boundary.value,r=input.receipt.value;
 for(const [k,v] of Object.entries(input).filter(([k,v])=>v&&v.pin&&typeof v.text==="string"))ck("full-retained-pin:"+k,samePin(H.pin(v.text),v.pin));
 ck("original-input-binding",samePin(b.original,input.original.pin));ck("coupling-input-binding",samePin(b.incoming_coupling,input.coupling.pin));
 ck("selector-input-binding",samePin(b.program,input.selector.pin));ck("finite-preimage-binding",samePin(b.unique_preimage_source,input.preimage.pin));
 ck("receipt-selector",samePin(r.program,input.selector.pin));ck("receipt-boundary",samePin(r.boundary,input.boundary.pin));ck("receipt-data",samePin(r.data,input.selection.pin));
 ck("status-computational",s.status==="COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED"&&r.status==="EXECUTED_ONCE_COMPUTATIONAL_NOT_LEAN_VERIFIED");
 ck("reported-no-transition-or-lean",s.transition_model_calls===0&&s.Lean_invocations===0&&r.transition_model_calls===0&&b.model_calls===0);
 ck("retained-incoming-not-recomputed",s.source21_raw_recomputed===false&&r.source21_raw_recomputed===false);
 ck("fixed-root",eq(b.root,[10,1,6,9])&&eq([s.root.V,s.root.K,s.root.x,s.root.y],b.root));
 ck("fixed-source21",eq(s.source21,[9,5,13,6,8,7,9,13,12,10,12,14])&&eq(b.source21,s.source21)&&b.inward21===0&&s.source21_carry===0);
 ck("complete-root-record",eq(d.parameters[s.original_root_index],s.root)&&s.original_root_index===636);
 const pre=input.coupling.value.all_relevant_preimages.filter(x=>x.V===10&&x.K===1&&x.x===6&&x.y===9);
 ck("one-retained-preimage",pre.length===1);
 ck("exact-retained-preimage",pre[0].a===12&&pre[0].d===14&&pre[0].c21===0&&pre[0].row22_index===636&&eq(pre[0].row21,s.source21));
 ck("initial-low-record-metadata",pre[0].low21===1&&pre[0].low22===0);
 ck("complete-join36-preserved",eq(s.join36,p.join36));ck("complete-join45-preserved",eq(s.join45,p.join45));
 const earlyLast=d.early_stages[d.early_stages.length-1],commonFirst=d.common_stages[0],inverse=new Map();
 ck("join36-stages",earlyLast.phase===36&&commonFirst.phase===36&&s.join36.length===earlyLast.states.length);
 for(let i=0;i<s.join36.length;i++){
  const j=s.join36[i];ck("join36-index:"+i,Number.isInteger(j)&&j>=0&&j<commonFirst.states.length&&!inverse.has(j));
  ck("join36-row:"+i,eq(earlyLast.states[i],commonFirst.states[j]));inverse.set(j,i);joins.push({phase:36,early_index:i,common_index:j,row:earlyLast.states[i]});
 }
 const commonLast=d.common_stages[d.common_stages.length-1];
 ck("join45-stages",commonLast.phase===45&&s.join45.length===commonLast.states.length);
 for(let i=0;i<s.join45.length;i++){
  const j=s.join45[i],branch=j.branch==="A"?d.twelve_fourteen_branch:j.branch==="B"?d.other45_branch:null;
  ck("join45-index:"+i,!!branch&&Number.isInteger(j.index)&&j.index>=0&&j.index<branch[0].states.length);
  ck("join45-row:"+i,branch[0].phase===45&&eq(commonLast.states[i],branch[0].states[j.index]));joins.push({phase:45,common_index:i,branch:j.branch,branch_index:j.index,row:commonLast.states[i]});
 }
 ck("normalization-explicit",s.normalized36_to37_source_indices===true);
 const byPhase=new Map([...d.early_stages,...d.common_stages.slice(1)].map(x=>[x.phase,x]));
 function rawEdge(phase,index){
  const st=byPhase.get(phase);if(!st||!Number.isInteger(index)||index<0||index>=st.edges.length)throw Error("edge reference "+phase+":"+index);
  const raw=st.edges[index],normal=phase===37?[inverse.get(raw[0]),raw[1],raw[2]]:raw;
  return{phase,index,raw,normalized:normal};
 }
 ck("exact-schedule",eq(s.common.map(l=>l.phase),[21,23,25,27,29,31,33,35,37,39,41,43,45]));
 for(let j=0;j<s.common.length;j++){
  const lev=s.common[j],map=new Map();
  for(const n of lev.nodes){
   const key=n.index+"/"+n.carry;ck("unique-node:"+lev.phase+":"+key,!map.has(key));
   ck("node-bit:"+lev.phase+":"+key,n.carry===0||n.carry===1);
   ck("node-row-origin:"+lev.phase+":"+key,lev.phase===21?n.index===0&&eq(n.row,s.source21):eq(n.row,byPhase.get(lev.phase).states[n.index]));
   map.set(key,n);nodes.push({phase:lev.phase,...n});
  }
  if(j===0){ck("initial-singleton",lev.nodes.length===1&&lev.nodes[0].carry===0&&lev.edges.length===0);continue;}
  const src=s.common[j-1],srcMap=new Map(src.nodes.map(n=>[n.index+"/"+n.carry,n])),targetKeys=new Set();
  for(let i=0;i<lev.edges.length;i++){
   const e=lev.edges[i],id=lev.phase+":"+i;
   ck("edge-source-in-previous:"+id,srcMap.has(e.source+"/"+e.carry));
   ck("edge-target-in-current:"+id,map.has(e.target+"/"+e.following));
   ck("edge-carry-bounds:"+id,[e.carry,e.middle_carry,e.following].every(c=>c===0||c===1));
   const second=rawEdge(lev.phase,e.second_edge);
   ck("second-edge-exact:"+id,eq(second.normalized,[e.middle,e.middle_carry,e.target]));
   let first=null;
   if(src.phase===21){
    ck("initial-saved-middle:"+id,e.source===0&&e.carry===0&&e.middle===636&&e.first_edge==="RETAINED_INCOMING21_RAW");
    ck("initial-raw-record-not-fabricated:"+id,eq(d.parameters[e.middle].row,s.root.row)&&eq(srcMap.get(e.source+"/"+e.carry).row,pre[0].row21));
   }else{
    first=rawEdge(src.phase+1,e.first_edge);
    ck("first-edge-exact:"+id,eq(first.normalized,[e.source,e.carry,e.middle]));
   }
   const sourceRow=srcMap.get(e.source+"/"+e.carry).row,middleRow=byPhase.get(src.phase+1).states[e.middle],targetRow=map.get(e.target+"/"+e.following).row;
   ck("middle-row-present:"+id,Array.isArray(middleRow));ck("target-row-origin:"+id,eq(targetRow,byPhase.get(lev.phase).states[e.target]));
   edges.push({source_phase:src.phase,target_phase:lev.phase,selected_edge_index:i,selected:e,source_row:sourceRow,middle_row:middleRow,target_row:targetRow,first_original:first,second_original:second});
   targetKeys.add(e.target+"/"+e.following);
  }
  ck("node-target-union-complete:"+lev.phase,eq([...targetKeys].sort(),[...map.keys()].sort()));
 }
 ck("counts-nodes",nodes.length===485&&s.counts.common_nodes===485);
 ck("counts-edges",edges.length===1197&&s.counts.common_edges===1197);
 ck("first-empty45",s.common.find(l=>l.nodes.length===0)?.phase===45&&s.counts.first_empty_common===45);
 ck("no-retained45nodes-or-edges",s.common[s.common.length-1].nodes.length===0&&s.common[s.common.length-1].edges.length===0);
 for(const tag of ["A","B"])ck("unused-empty-late-branch:"+tag,s.branches[tag].every(l=>l.nodes.length===0&&l.edges.length===0)&&s.counts.branch_nodes[tag]===0);
 const lowKeys=new Set();
 for(let i=0;i<s.low_carry_records.length;i++){
  const x=s.low_carry_records[i],k=x.phase+"|"+x.row.join(",");ck("unique-low-record:"+i,!lowKeys.has(k));lowKeys.add(k);
  ck("low-record-bit-bound:"+i,[x.left_low,x.low_exit].every(v=>v===0||v===1));
  ck("low-record-original-row:"+i,x.phase===21?eq(x.row,s.source21):byPhase.get(x.phase).states.some(q=>eq(q,x.row)));
 }
 ck("low-record-count",s.low_carry_records.length===63&&s.counts.additional_low_records===63);
 ck("receipt-counts-exact",eq(r.counts,s.counts));
 ck("no-late-source-generation",input.sourceIndex.files.every(f=>!/(?:Tree|Step)(?:47|49|51|53)/.test(f.module)));
 const selector=input.selector.text;
 ck("selector-only-saved-edge-blocks",selector.includes("for(let s=23;s<=43;s+=2)")&&selector.includes('first_edge:"RETAINED_INCOMING21_RAW"'));
 ck("selector-no-new-partialRaw-evaluation",!/\bpartialRaw\s*\(/.test(selector)&&!/\b(?:nextStates|transition|model)\s*\(/.test(selector));
 ck("selector-actual-old-guard",selector.includes("const oldOK=(t,q,c,n)=>t%2===1||q.at(-1)!==9||lowExit(t,q)===c||n!==c;"));
 ck("selector-exact-three-row-guard",selector.includes("const newOK=(t,q,r,c,d,e)=>r.at(-1)!==9||lowExit(t,q)===c||d!==c||lowExit(t+1,r)!==c||e!==c;"));
 ck("selector-no-four-row-guard",!/\bfourOK\b|\bfour_ok\b|\bfuture_four_ok\b/.test(selector));
 return{schema:"p196-semantic-finite26-saved-lineage-comparison-v1",status:"SAVED_RECORD_IDENTITIES_PASS_NO_SELECTOR_OR_MODEL_EXECUTION",counts:{checks:checks.length,nodes:nodes.length,edges:edges.length,joins36:s.join36.length,joins45:s.join45.length,low_records:s.low_carry_records.length},checks,all_selected_nodes:nodes,all_selected_edge_references:edges,all_joins:joins,complete_low_record_metadata:s.low_carry_records,exact_retained_preimage:pre[0],input_pins:Object.fromEntries(Object.entries(input).filter(([k,v])=>v?.pin).map(([k,v])=>[k,v.pin])),qualification:{transition_model_reexecution:false,selector_reexecution:false,arithmetic_formula_reexecution:false,source_generator_reexecution:false,Lean_invocations:0,filter_completeness:"Future Lean finite predicates quantify over all carries and guard-satisfying edges. This review compares every stored selected row/edge reference and the full source predicate; it does not rerun the selector or numerical carry formulas."}};
}
