function reviewFiveCarrySavedData(input,H) {
 const {selection,parent,prior,index,records}=input;
 let checkCount=0;
 const check=(ok,id)=>{checkCount++;if(!ok)throw Error(id);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const tuple=p=>[p.V,p.K,p.x,p.y].join(",");
 const nodeKey=n=>n.index+"|"+n.carry;
 const rowKey=n=>JSON.stringify(n.row)+"|"+n.carry;
 const expected=[[10,0,13,11],[10,1,2,8],[10,1,2,9],[10,1,3,9],[14,1,4,2]];
 const expectedRows=[
 [18,11,6,13,16,15,9,7,6,1,13,11],
 [18,11,6,13,16,15,9,7,6,2,2,8],
 [18,11,6,13,16,15,9,7,6,2,2,9],
 [18,11,6,13,16,15,9,7,6,2,3,9],
 [18,11,6,13,16,15,9,7,6,10,4,2]];
 check(eq(selection.parameters.map(p=>[p.V,p.K,p.x,p.y]),expected),"exact_five_parameters");
 check(eq(selection.parameters.map(p=>p.row),expectedRows),"exact_five_seed_rows");
 check(selection.initial_carry_states===10,"ten_initial_tags");
 check(selection.transition_model_calls===0&&selection.Lean_invocations===0,"recorded_no_model_or_Lean");
 check(index.status==="NOT_INVOKED"&&index.source_count===48,"index_status_scope");
 check(eq(index.selection,records.selection),"index_selection_identity");
 check(eq(index.generator,records.generator),"index_generator_identity");
 const excluded=new Set(prior.excluded_original_survivors.map(tuple));
 const initial=selection.stages.early[0];
 for(let j=0;j<selection.parameters.length;j++){
  const p=selection.parameters[j],i=parent.parameters.findIndex(x=>tuple(x)===tuple(p));
  check(i>=0,"original_parameter:"+j);
  check(eq(parent.early_stages[0].states[i],p.row),"original_seed_row:"+j);
  check(excluded.has(tuple(p)),"selected_prior_exclusion:"+j);
  for(let c=0;c<2;c++){
   const n=initial.nodes.find(x=>x.index===i&&x.carry===c);
   check(!!n&&n.roots===(1<<j)&&eq(n.row,p.row),"initial_actual_carry_side:"+j+":"+c);
  }
 }
 const map={early:parent.early_stages,common:parent.common_stages,A:parent.twelve_fourteen_branch,B:parent.other45_branch};
 const stageRecords=[];let nodes=0,edges=0;
 for(const [tag,levels] of Object.entries(selection.stages)){
  const g=map[tag];check(!!g&&levels.length===g.length,"saved_stage_count:"+tag);
  for(let j=0;j<levels.length;j++){
   const l=levels[j],original=g[j],before=checkCount,keys=new Set(),rk=new Set();
   check(l.phase===original.phase,"phase_identity:"+tag+":"+j);
   if(j)check(l.phase===levels[j-1].phase+1,"consecutive_phase:"+tag+":"+j);
   const current=new Map();
   for(let k=0;k<l.nodes.length;k++){
    const n=l.nodes[k],id=tag+":"+l.phase+":"+k;
    check(Number.isInteger(n.index)&&n.index>=0&&n.index<original.states.length,"node_index:"+id);
    check(n.carry===0||n.carry===1,"node_carry:"+id);
    check(Number.isInteger(n.roots)&&n.roots>0&&n.roots<32,"node_root_mask:"+id);
    check(eq(n.row,original.states[n.index]),"complete_original_row:"+id);
    check(Array.isArray(n.row)&&n.row.length>0&&n.row.every(x=>Number.isInteger(x)&&x>=0&&x<=18),"row_digit_bounds:"+id);
    check(!keys.has(nodeKey(n))&&!rk.has(rowKey(n)),"no_duplicate_tag:"+id);
    keys.add(nodeKey(n));rk.add(rowKey(n));current.set(nodeKey(n),n);
   }
   if(j===0)check(l.edges.length===0,"initial_no_incoming_edges:"+tag);
   const previous=j?new Map(levels[j-1].nodes.map(n=>[nodeKey(n),n])):null;
   const edgeKeys=new Set(),incomingMasks=new Map();
   for(let k=0;k<l.edges.length;k++){
    const e=l.edges[k],id=tag+":"+l.phase+":"+k;
    check(j>0,"edge_has_preceding_stage:"+id);
    check(Number.isInteger(e.original_edge)&&e.original_edge>=0&&e.original_edge<original.edges.length,"original_edge_index:"+id);
    check(eq(original.edges[e.original_edge],[e.source,e.carry,e.target]),"entire_original_edge:"+id);
    check((e.carry===0||e.carry===1)&&(e.following===0||e.following===1),"both_edge_carry_bits:"+id);
    const src=previous.get(e.source+"|"+e.carry),dst=current.get(e.target+"|"+e.following);
    check(!!src&&!!dst,"both_exact_tagged_endpoints:"+id);
    check(e.roots===src.roots,"exact_source_origin_mask:"+id);
    check((dst.roots&e.roots)===e.roots,"target_preserves_source_origins:"+id);
    const ek=e.original_edge+"|"+e.following;
    check(!edgeKeys.has(ek),"no_duplicate_saved_edge_carry:"+id);edgeKeys.add(ek);
    incomingMasks.set(e.target+"|"+e.following,(incomingMasks.get(e.target+"|"+e.following)||0)|e.roots);
   }
   if(j)for(const n of l.nodes)check(incomingMasks.get(nodeKey(n))===n.roots,"saved_incoming_origin_union:"+tag+":"+l.phase+":"+nodeKey(n));
   const count={phase:l.phase,nodes:l.nodes.length,rows:new Set(l.nodes.map(n=>n.index)).size,edges:l.edges.length};
   check(eq(selection.counts[tag][j],count),"declared_stage_counts:"+tag+":"+j);
   stageRecords.push({branch:tag,...count,checks:checkCount-before,complete_nodes_pin:H.pin(JSON.stringify(l.nodes)),complete_edges_pin:H.pin(JSON.stringify(l.edges)),original_stage_pin:H.pin(JSON.stringify(original))});
   nodes+=l.nodes.length;edges+=l.edges.length;
  }
 }
 check(nodes===11112&&selection.total_nodes===nodes,"all_stored_node_count");
 check(edges===15993&&selection.total_edges===edges,"all_stored_edge_count");
 const e36=selection.stages.early.at(-1),c36=selection.stages.common[0],cm=new Map(c36.nodes.map(n=>[nodeKey(n),n]));
 check(e36.phase===36&&c36.phase===36,"same_phase36_seam");
 const seam=[];
 for(const n of e36.nodes){
  const mapped=prior.join36[n.index],target=cm.get(mapped+"|"+n.carry);
  check(Number.isInteger(mapped)&&!!target,"stored_phase36_index_join");
  check(eq(n.row,target.row)&&n.carry===target.carry&&n.roots===target.roots,"complete_phase36_row_carry_origin_identity");
  seam.push({early_index:n.index,common_index:mapped,carry:n.carry,roots:n.roots,row_pin:H.pin(JSON.stringify(n.row))});
 }
 check(seam.length===370&&c36.nodes.length===370,"all_phase36_seam_records");
 const levels=selection.stages.early.concat(selection.stages.common.slice(1));
 check(levels.length===24,"finite_stage_count");
 check(levels.reduce((n,l)=>n+l.nodes.length,0)===10742,"finite_node_count_without_duplicate36");
 const expectedCounts=[[5,5],[6,4],[10,10],[10,10],[20,20],[19,21],[40,40],[39,37],[75,75],[55,49],[101,101],[92,89],[180,180],[165,156],[185,185],[166,164],[325,325],[254,260],[504,504],[416,413],[814,814],[639,638],[1261,1261],[0,0]];
 const expectedWidths=[12,12,12,11,11,11,11,10,10,10,10,9,9,9,9,8,8,8,8,7,7,7,7,null];
 const finiteStages=[];
 let parts=0;
 for(let j=0;j<levels.length;j++){
  const l=levels[j],counts=[0,1].map(c=>l.nodes.filter(n=>n.carry===c).length);
  check(l.phase===22+j&&eq(counts,expectedCounts[j]),"exact_finite_carry_counts:"+j);
  check(l.nodes.every(n=>n.row.length===expectedWidths[j]),"exact_retained_depth:"+j);
  if(j<23)parts+=Math.ceil(counts[0]/16)+Math.ceil(counts[1]/16);
  finiteStages.push({phase:l.phase,counts,width:expectedWidths[j]});
 }
 check(parts===694&&index.counts.closed_partitions===parts,"all_694_partitions");
 check(levels.at(-1).nodes.length===0&&levels.at(-1).phase===45,"empty_phase45");
 check(selection.stages.A.every(s=>s.nodes.length===0&&s.edges.length===0)&&selection.stages.B.every(s=>s.nodes.length===0&&s.edges.length===0),"no_later_conditional_branch_used");
 check(selection.first_empty.length===5&&selection.first_empty.every((x,j)=>x.first_empty_phase===45&&eq(x.parameter,selection.parameters[j])),"recorded_five_first_empty45");
 const lowKeys=new Set(prior.low_carry_records.map(r=>r.phase+"|"+r.row.join(",")));
 check(prior.low_carry_records.length===312&&selection.reused_low_records===312,"all_reused_low_records");
 const additional=[];
 for(const r of selection.additional_low_records){
  const k=r.phase+"|"+r.row.join(",");
  check(!lowKeys.has(k),"no_duplicate_or_recomputed_low_record:"+k);lowKeys.add(k);
  check(r.phase%2===0&&r.row.at(-1)===9,"clock_one_nine_low_record:"+k);
  check((r.left_low===0||r.left_low===1)&&(r.low_exit===0||r.low_exit===1),"stored_low_bits:"+k);
  additional.push({phase:r.phase,row_pin:H.pin(JSON.stringify(r.row)),left_low:r.left_low,low_exit:r.low_exit});
 }
 check(additional.length===181,"181_additional_stored_low_records");
 const sb=records.selection_boundary_value,se=records.selection_execution_value,cb=records.clock_boundary_value,ce=records.clock_execution_value;
 check(eq(sb.selector,records.selector)&&eq(sb.graph,records.parent)&&eq(sb.clock_one_result,records.clock_result)&&eq(sb.Spec,records.spec),"complete_selection_boundary_pins");
 check(eq(sb.parameters,selection.parameters),"boundary_exact_parameters");
 check(eq(se.selector,records.selector)&&eq(se.boundary,records.selection_boundary)&&eq(se.data,records.selection),"complete_selection_execution_pins");
 check(se.total_nodes===nodes&&se.total_edges===edges&&se.additional_low_records===181&&eq(se.first_empty,selection.first_empty),"execution_exact_reported_counts");
 check(se.transition_model_calls===0&&se.Lean_invocations===0,"selection_execution_qualification");
 check(eq(cb.program,records.clock_program)&&eq(cb.inputs.graph,records.parent)&&eq(cb.inputs.Spec,records.spec),"upstream_boundary_pins");
 check(eq(ce.program,records.clock_program)&&eq(ce.boundary,records.clock_boundary)&&eq(ce.result,records.clock_result),"upstream_execution_pins");
 check(ce.transition_model_calls===0&&ce.Lean_invocations===0,"upstream_execution_qualification");
 check(eq(sb.left_rows,cb.left_rows)&&eq(sb.left_rows,records.left_rows),"both_physical_stock_copies_exact");
 return{schema:"p196-five-carry-saved-data-independent-comparison-v1",status:"PASS_SAVED_RECORD_IDENTITY_ONLY_NO_SELECTOR_OR_TRANSITION_EXECUTION",check_count:checkCount,source_index:records.index,selection:records.selection,parent:records.parent,clock_result:records.clock_result,stage_records:stageRecords,phase36_seam:seam,finite_stages:finiteStages,additional_low_records:additional,counts:{all_stored_nodes:nodes,all_stored_edges:edges,finite_nodes:10742,closed_partitions:parts,phase36_seam_records:seam.length},reviewer_model_calls:0,reviewer_selector_calls:0,reviewer_Lean_invocations:0};
}