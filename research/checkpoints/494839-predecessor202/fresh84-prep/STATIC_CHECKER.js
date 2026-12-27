function auditFresh84Preparation(p,H) {
  const checks=[], add=(id,ok,detail)=>{checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(id);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const val=x=>x.value??JSON.parse(x.text);
  const input=val(p.input),api=val(p.api),bindings=val(p.bindings),boundary=val(p.boundary);
  for(const [name,a] of Object.entries(p.artifacts))add("artifact."+name,eq(H.pin(a.text),a.pin));
  function inverse(name,old,current,inv,expectedCount){
    const v=val(inv); add(name+".count",v.operations.length===expectedCount);
    add(name+".baseline",eq(H.pin(old.text),v.baseline));
    add(name+".current",eq(H.pin(current.text),v.current));
    let out=old.text;
    for(let j=0;j<v.operations.length;j++){const op=v.operations[j];add(name+".forward_unique."+j,out.split(op.before).length===2);out=out.replace(op.before,op.after);}
    add(name+".forward_complete",out===current.text);
    for(let j=v.operations.length-1;j>=0;j--){const op=v.operations[j];add(name+".reverse_unique."+j,out.split(op.after).length===2);out=out.replace(op.after,op.before);}
    add(name+".reverse_complete",out===old.text);
  }
  inverse("program_inverse",p.baselineProgram,p.program,p.programInverse,8);
  inverse("driver_inverse",p.baselineDriver,p.driver,p.driverInverse,3);
  add("input.scope",input.phase===45&&input.depth===7&&input.query_count===84&&input.query_rows.length===84&&input.query_bindings.length===84);
  add("input.provider_counts",eq(input.provider_groups.map(g=>[g.group_id,g.count,g.rows.length]),[["earlier_one45",135,135],["pending_third45",93,93]]));
  add("input.fixed_limits",eq(input.limits,{wall_ms:10000,output_utf8_bytes:262144,max_row_pairs:19152}));
  add("input.ascii",/^[\x00-\x7f]*$/.test(p.input.text));
  add("input.pairs",84*(135+93)===19152&&19152*7===134064);
  for(let g=0;g<2;g++){
    const rows=input.provider_groups[g].rows;
    add("provider."+g+".unique",new Set(rows.map(r=>JSON.stringify(r))).size===rows.length);
    add("provider."+g+".nat7",rows.every(r=>r.length===7&&r.every(x=>Number.isInteger(x)&&x>=0&&x<=18)));
  }
  add("query.unique",new Set(input.query_rows.map(r=>JSON.stringify(r))).size===84);
  add("query.nat7",input.query_rows.every(r=>r.length===7&&r.every(x=>Number.isInteger(x)&&x>=0&&x<=18)));
  add("old135.same_input",eq(input.provider_groups[0].rows,val(p.baselineInput).provider_rows));
  add("old93.same_input",eq(input.provider_groups[1].rows,val(p.baselineInput).query_rows));
  add("literal_bindings.exact",eq(input.query_bindings,bindings.query_bindings));
  const original=p.original.value,byId=new Map(original.nodes.map(n=>[n.id,n])),contextById=new Map(original.context_table.map(c=>[c.id,c]));
  const terminals=original.nodes.filter(n=>n.phase===45);
  add("query.all_original_terminals",eq([...input.query_bindings.map(b=>b.original_terminal45_node_id)].sort((a,b)=>a-b),terminals.map(n=>n.id).sort((a,b)=>a-b)));
  let contextCount=0;
  for(let i=0;i<84;i++){
    const b=input.query_bindings[i],node=byId.get(b.original_terminal45_node_id);
    add("query."+i+".identity",b.query_index===i&&b.literal_row_index===i&&node?.phase===45&&eq(input.query_rows[i],node.prefix));
    add("query."+i+".all_roots",eq(b.source_root_ids,node.context_ids));
    const wanted=node.context_ids.map(id=>{const c=contextById.get(id);return {root_id:id,original55_query_index:c.original_query_index,original575116_node_id:c.original_node_id,original_phase27_context_ids:c.original_context_ids};});
    add("query."+i+".all_context_identities",eq(b.source_context_identities,wanted));
    add("query."+i+".original55",eq(b.original55_query_ids,wanted.map(c=>c.original55_query_index)));
    add("query."+i+".original_nodes",eq(b.original575116_node_ids,wanted.map(c=>c.original575116_node_id)));
    add("query."+i+".phase27_contexts",eq(b.original_phase27_context_ids,[...new Set(wanted.flatMap(c=>c.original_phase27_context_ids))].sort((a,b)=>a-b)));
    contextCount+=wanted.length;
  }
  add("query220.all_context_incidence",contextCount===220);
  add("input.original_identity",eq(input.provenance.original_result,p.original.pin));
  add("boundary.exact_bindings",eq(boundary.input,p.input.pin)&&eq(boundary.program,p.program.pin)&&eq(boundary.complete_api,p.api.pin)&&eq(boundary.literal_bindings,p.bindings.pin));
  add("boundary.not_invoked",boundary.status==="FROZEN_SOURCE_INPUT_CONTROL_PARENT_PEER_PENDING_NOT_INVOKED"&&boundary.invocations.current_lookup===0);
  add("boundary.scope",boundary.scope.row_pairs===19152&&boundary.scope.queries===84&&boundary.scope.preserve_all_220_source_context_incidences===true);
  add("boundary.limits",eq(boundary.limits,input.limits));
  const program=p.program.text,driver=p.driver.text;
  add("program.literal_equality_preserved",program.includes("if(row.every((x,i)=>x===other[i]))matches.push({provider_group_index,provider_group:group.group_id,provider_index});"));
  add("program.no_early_match_break",!program.includes("break")&&!program.includes("find(")&&!program.includes("findIndex("));
  add("program.every_group_index",program.includes("provider_group_index<input.provider_groups.length")&&program.includes("provider_index<group.rows.length"));
  add("program.all_records",program.includes("records.push({query_index,row,query_identity:input.query_bindings[query_index],matches,covered:matches.length>0});"));
  add("program.complete_pair_guard",program.includes('if(row_pairs!==19152)throw Error("complete row pair count");'));
  add("program.no_transition_api",!/(?:partialEdgeB|partialRaw|norm|contains|headGuard|oneGuard)\s*\(/.test(program));
  add("program.output_wall_guards",program.includes('if(JSON.stringify(result).length>input.limits.output_utf8_bytes)throw Error("output limit");')&&program.includes('if(Date.now()-started>input.limits.wall_ms)throw Error("final wall limit");'));
  add("program.no_io",!/(?:tools\.|fetch\s*\(|require\s*\(|process\.|exec\s*\(|eval\s*\()/.test(program));
  const expected=JSON.parse(driver.slice(driver.indexOf("const expected=")+"const expected=".length,driver.indexOf(";\n  const samePin")));
  add("driver.three_expected_pins",eq(expected,{boundary:p.boundary.pin,program:p.program.pin,input:p.input.pin}));
  const entry=driver.indexOf('const evaluator=(0,eval)');
  for(const token of ["BOUNDARY_PIN","PROGRAM_PIN","INPUT_PIN","ACTIVATION_IDENTITY","CONSUMED_IDENTITY","DRIVER_IDENTITY","REMOTE_MARKERS_REQUIRED","PARENT_RELEASE_REQUIRED","CONSUMED_MARKER_REQUIRED","CONSUMED_RELEASE","RELEASE_DRIVER","SINGLE_CALL_ONLY"])add("driver.before_entry."+token,driver.indexOf(token)>=0&&driver.indexOf(token)<entry);
  add("driver.exact_attempt",driver.includes('boundary.attempt==="fresh84-phase45-membership-01"'));
  add("driver.consumed_release_matches",driver.includes('samePin(consumed.activation_artifact||{},bundle.activation_artifact)'));
  add("driver.remote_markers",driver.includes("bundle.activation_remote_full_readback===true")&&driver.includes("bundle.consumed_remote_full_readback===true"));
  add("driver.only_one_evaluator_call",(driver.match(/const outcome=evaluator\(/g)||[]).length===1);
  add("driver.no_retry",driver.includes("bundle.calls_before===0 && bundle.retries===0")&&driver.includes('status:"FAILED_NO_AUTOMATIC_RETRY"'));
  add("driver.outcome_retained",driver.includes('retain({stage:"FINAL_OUTCOME",outcome});')&&driver.includes('retain({stage:"DRIVER_FAILURE",failure});'));
  add("api.counts",api.records.length===41&&api.whole_sources.length===17);
  for(const c of p.priorApiChecks)add("retained."+c.id,c.pass);
  for(const c of bindings.checks)add("retained."+c.id,c.pass);
  const outputUpper=p.input.pin.bytes+84*512+8192;
  add("output.ascii_static_bound",outputUpper<262144,{upper_bytes:outputUpper,reason:"Each provider group has unique rows, so at most two match records per query. The input already contains every copied row, identity and provenance string. Additional fixed keys, bounded counters, both index lists and group summaries fit within 84*512+8192 ASCII bytes."});
  return {schema:"p196-fresh84-preparation-static-comparison-v1",status:"PASS_SOURCE_INPUT_CONTROL_NOT_INVOKED",checks,checks_count:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),counts:{queries:84,provider_groups:2,provider_rows:[135,93],row_pairs:19152,original_context_incidences:contextCount,full_api_records:41,whole_sources:17},output_upper_bound_bytes:outputUpper,program_inverse:val(p.programInverse),driver_inverse:val(p.driverInverse),full_program:program,full_driver:driver,boundary,qualification:{query_calls:0,transition_calls:0,guard_calls:0,native_calls:0,old_queries_replayed:0,comparison_result:"PENDING_PARENT_RELEASE_AND_SINGLE_INVOCATION"}};
}
