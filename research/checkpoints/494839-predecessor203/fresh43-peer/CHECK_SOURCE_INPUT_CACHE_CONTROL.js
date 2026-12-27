function independentlyReviewFresh43(input) {
 const {docs,index,cache,oldResult,fresh51,api,H,integrity,recovery}=input;
 const byPath=new Map(docs.map(d=>[d.path,d])),get=p=>{if(!byPath.has(p))throw Error("Missing "+p);return byPath.get(p);};
 const parse=p=>JSON.parse(get(p).text),checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinKeys=["git_blob","bytes","sha256"],pin=p=>Object.fromEntries(pinKeys.map(k=>[k,p[k]]));
 const brief=v=>{const s=JSON.stringify(v);return s.length<=200?v:{json_pin:H.pin(s)};};
 const ck=(id,p,e={})=>checks.push({id,status:p?"PASS":"FAIL",...e});
 const eq=(id,a,b)=>ck(id,same(a,b),same(a,b)?{value:brief(a)}:{actual:a,expected:b});
 const i=parse("INPUT.json"),oldInput=parse("reference/OLD87_INPUT.json"),lookup=parse("reference/FRESH84_RESULT.json");
 const program=get("PROGRAM.js").text,oldProgram=get("reference/OLD87_PROGRAM.js").text,iv=parse("PROGRAM_INVERSE.json");
 const driver=get("DRIVER.js").text,oldDriver=get("history/DRIVER.SOURCE01.js").text,di=parse("DRIVER_INVERSE.json");
 const boundary=parse("BOUNDARY.json"),oldBoundary=parse("history/BOUNDARY.SOURCE01.json");
 eq("scope.files",index.files.length,73);eq("scope.verified_documents",docs.length,73);
 for(const f of index.files){const d=get(f.path);eq("custody."+f.path,pin(d.pin),pin(f));ck("custody.readback."+f.path,d.remote_readback===true);}
 eq("identity.current_program",pin(H.pin(program)),pin(boundary.program));
 eq("identity.current_input",pin(H.pin(get("INPUT.json").text)),pin(boundary.input));
 eq("identity.current_driver",pin(H.pin(driver)),pin(boundary.driver));
 eq("identity.integrity_helper",pin(H.pin(integrity.text)),pin(boundary.integrity_helper));
 eq("identity.cache",pin(recovery.cache),pin(boundary.saved_cache));
 eq("identity.saved_original",pin(recovery.old_result),pin(i.provenance.prior_saved_result));
 eq("identity.fresh84",pin(H.pin(get("reference/FRESH84_RESULT.json").text)),pin(i.provenance.fresh84_result));
 eq("identity.original_input",pin(H.pin(get("reference/OLD87_INPUT.json").text)),pin(i.provenance.prior_saved_input));
 eq("identity.current_partition",pin(H.pin(get("source/Terminal22Selected16FreshPhase45PartitionFinite.lean.txt").text)),pin(i.provenance.partition_source));
 eq("identity.current_context",pin(H.pin(get("source/Terminal22Selected16FreshPhase45PartitionContext.lean.txt").text)),pin(i.provenance.actual_context));
 eq("identity.old_math_pin",pin(H.pin(oldProgram)),pin(iv.original_program));
 eq("identity.new_math_pin",pin(H.pin(program)),pin(iv.current_program));
 const block=s=>s.slice(s.indexOf("  const div = "),s.indexOf("  const depth=s=>"));
 eq("math.full_helper_block",block(program),block(oldProgram));
 eq("math.inverse_literal",block(program),iv.unchanged_physical_block.text);
 eq("math.block_pin",pin(H.pin(block(program))),pin(iv.unchanged_physical_block.pin));
 for(const[k,a,b]of[["old",iv.unchanged_physical_block.old_start_utf8,iv.unchanged_physical_block.old_end_utf8],["new",iv.unchanged_physical_block.new_start_utf8,iv.unchanged_physical_block.new_end_utf8]]){
  const bytes=H.utf8(k==="old"?oldProgram:program),part=H.utf8(iv.unchanged_physical_block.text);
  ck("math."+k+".byte_interval",b-a===part.length&&part.every((v,j)=>bytes[a+j]===v),{start:a,end:b});
 }
 let reverted=program;
 for(let n=iv.suffix_edits.length-1;n>=0;n--){const e=iv.suffix_edits[n];eq("inverse.suffix."+n+".unique",reverted.split(e.after).length-1,1);reverted=reverted.replace(e.after,e.before);}
 ck("inverse.prefix",reverted.startsWith(iv.prefix.after));reverted=iv.prefix.before+reverted.slice(iv.prefix.after.length);
 eq("inverse.whole_old",reverted,oldProgram);
 let evolved=oldProgram;ck("forward.prefix",evolved.startsWith(iv.prefix.before));evolved=iv.prefix.after+evolved.slice(iv.prefix.before.length);
 for(let n=0;n<iv.suffix_edits.length;n++){const e=iv.suffix_edits[n];eq("forward.suffix."+n+".unique",evolved.split(e.before).length-1,1);evolved=evolved.replace(e.before,e.after);}
 eq("inverse.whole_current",evolved,program);
 for(const f of["left_rows","terminal_domains","pair53_domain","source_pins"])eq("unchanged_input."+f,i[f],oldInput[f]);
 for(const s of i.source_pins)eq("input.source_pin."+s.role,pin(get(s.path).pin),pin(s));
 eq("schema.input",i.schema,"p196-fresh43-phase45-through53-input-v1");
 eq("scope.phase",[i.source_phase,i.terminal_phase],[45,53]);
 eq("scope.limit",i.limits,{wall_ms:15000,max_nodes:21973,max_bit_obligations:21930,max_context_witnesses:26112,max_output_bytes:134217728,max_prior_records:3912});
 eq("scope.node_bound",i.limits.max_nodes,43*(2**9-1));
 eq("scope.bit_bound",i.limits.max_bit_obligations,2*43*(2**8-1));
 eq("scope.witness_bound",i.limits.max_context_witnesses,102*2**8);
 eq("lookup.status",lookup.status,"COMPLETE");eq("lookup.original_rows",lookup.records.length,84);
 const missing=lookup.records.filter(r=>r.covered===false);
 eq("input.missing_count",missing.length,43);eq("input.root_count",i.roots.length,43);eq("input.context_count",i.context_table.length,102);
 const contextIds=new Set(),rootKeys=new Set();let cursor=0;
 for(let n=0;n<missing.length;n++){
  const old=missing[n],r=i.roots[n],q=old.query_identity,terminal=fresh51.nodes[q.original_terminal45_node_id];
  eq("input.root."+n,r,{id:n,query_index:old.query_index,prefix:old.row,context_ids:Array.from({length:q.source_context_identities.length},(_,k)=>cursor+k),source_binding:q});
  ck("input.root."+n+".unique",!rootKeys.has(r.prefix.join(",")));rootKeys.add(r.prefix.join(","));
  eq("input.root."+n+".depth",r.prefix.length,7);
  eq("input.root."+n+".original_node",[terminal.id,terminal.phase,terminal.prefix],[q.original_terminal45_node_id,45,r.prefix]);
  eq("input.root."+n+".all_original_contexts",terminal.context_ids,q.source_root_ids);
  for(const z of q.source_context_identities){
   const expected={id:cursor,root:n,source_lookup_query_index:old.query_index,original_terminal45_node_id:q.original_terminal45_node_id,source_phase36_root_id:z.root_id,original55_query_index:z.original55_query_index,original575116_node_id:z.original575116_node_id,original_phase27_context_ids:z.original_phase27_context_ids,source_result:"c4177747fc09f2a15927a9da0b888ae3ff92c35d"};
   eq("input.context."+cursor,i.context_table[cursor],expected);
   ck("input.context."+cursor+".unique",!contextIds.has(cursor));contextIds.add(cursor);
   const source=fresh51.context_table[z.root_id];
   eq("input.context."+cursor+".source_provenance",[source.root,source.original_query_index,source.original_node_id,source.original_context_ids],[z.root_id,z.original55_query_index,z.original575116_node_id,z.original_phase27_context_ids]);
   eq("input.context."+cursor+".code_is_not_fixed",source.code,null);
   eq("input.context."+cursor+".symbolic_code",source.code_constraint,"code.val/2=1");
   cursor++;
  }
 }
 eq("input.complete_context_coverage",cursor,102);
 eq("input.query_indices",i.roots.map(r=>r.query_index),lookup.missing_query_indices);
 const partition=get("source/Terminal22Selected16FreshPhase45PartitionFinite.lean.txt").text;
 const start=partition.indexOf("def unmatched45 : List (List Nat) := "),end=partition.indexOf("\n\ntheorem saved_counts",start);
 const literalText=partition.slice(start,end).split(":=")[1].trim();
 ck("input.unmatched_literal_grammar",/^[0-9,\s\[\]]+$/.test(literalText));
 eq("input.exact_Lean_unmatched43",JSON.parse(literalText),i.roots.map(r=>r.prefix));
 eq("old.status",oldResult.status,"COMPLETE");eq("old.original_bit_count",oldResult.edges.length,3912);
 eq("old.original_completion",[oldResult.counts.bit_obligations_attempted,oldResult.counts.bit_obligations_completed],[3912,3912]);
 eq("cache.schema",cache.schema,"p196-old87-frozen-bit-record-cache-v1");
 eq("cache.count",[cache.record_count,cache.records.length],[3912,3912]);
 eq("cache.source",pin(cache.source),pin(i.provenance.prior_saved_result));
 eq("cache.input",pin(cache.source_input),pin(i.provenance.prior_saved_input));
 eq("cache.projection_only",[cache.physical_evaluations,cache.guard_evaluations],[0,0]);
 const keys=new Set();let cachedAccepted=0;
 for(let n=0;n<cache.records.length;n++){
  const e=oldResult.edges[n],source=oldResult.nodes[e.source_id],r=cache.records[n],key=e.phase+"|"+source.prefix.join(",")+"|"+e.eta;
  const expected={key,phase:e.phase,prefix:source.prefix,eta:e.eta,raw:e.raw,destination:e.destination,partial_edge:e.partial_edge,target_guard:e.target_guard,original_edge_id:e.id,original_source_id:e.source_id};
  ck("cache.row."+n,same(r,expected)&&source.id===e.source_id&&source.phase===e.phase&&!keys.has(key)&&(e.eta===0||e.eta===1),{key,original_edge_id:e.id,original_source_id:e.source_id});
  keys.add(key);
  ck("cache.row."+n+".complete_conjunction",Object.keys(r.partial_edge.checks).join(",")==="phase_lt240,source_nonempty,source_bound,target_bound,inward_bound,high_exit_equal,moving_head,destination_equal"&&typeof r.partial_edge.value==="boolean"&&typeof r.target_guard.value==="boolean");
  if(e.target_id!==null)cachedAccepted++;
 }
 eq("cache.unique_count",keys.size,3912);eq("cache.accepted_count",cachedAccepted,3246);
 const branches=program.slice(program.indexOf("          if(old){"),program.indexOf("          ck(dst.length"));
 ck("cache.hit_copies_full_records",branches.startsWith('          if(old){\n            raw=old.raw;dst=old.destination;physical=old.partial_edge;guard=old.target_guard;'));
 const hit=branches.slice(0,branches.indexOf("          }else{"));
 ck("cache.hit_has_no_predicate_calls",!/(?:partialRaw|partialEdgeParts|oneGuardParts)\s*\(/.test(hit));
 ck("cache.miss_evaluates_once",branches.includes("raw=partialRaw(s,node.prefix,eta);dst=raw.slice(advance(s));")&&branches.includes("physical=partialEdgeParts(s,node.prefix,dst,eta,raw);")&&branches.includes("guard=oneGuardParts(s+1,dst);completedNew++;"));
 ck("cache.no_mutation",!/\b(?:old|prior)\.[A-Za-z_][A-Za-z0-9_]*\s*=(?!=)/.test(program));
 ck("control.both_bits",program.includes("for(const eta of [0,1])"));
 ck("control.complete_accounting",program.includes("edges.length===2*nodes.filter(n=>n.phase<53).length")&&program.includes("enteredNew===completedNew && completedNew+reused===edges.length"));
 ck("control.merging_identity",program.includes('const nodeKey=(s,p)=>s+"|"+p.join(",");'));
 ck("control.all_contexts",program.includes("const carried=physical.value&&guard.value?before:[];")&&program.includes("for(const c of carried)")&&program.includes("target.contexts.add(c);"));
 ck("control.representative_witness_only",program.includes("if(!target.witness.has(c))target.witness.set(c,node.witness.get(c).concat(edgeId));")&&program.includes("edges.push({id:edgeId"));
 ck("control.partial_roots_unknown",program.includes('status:complete?(terminal_ids.length?"SURVIVES_THROUGH53":"DEAD_BY53"):"UNKNOWN_PARTIAL"'));
 ck("control.partial_counts_null",program.includes("surviving_roots:complete?")&&program.includes("dead_roots:complete?"));
 ck("control.terminal53_guard",block(program).includes("const pair53_ok=t!==53 || input.pair53_domain.some(r=>equal(r,pair53));")&&block(program).includes("value:(restriction&&profile_ok)&&pair53_ok"));
 ck("control.guard_trim",block(program).includes("const base=q.slice(0,Math.max(0,q.length-1));"));
 ck("control.stops53",program.includes("for(let s=45;s<53;s++)"));
 ck("control.pre_serialization_custody",program.includes('retain({stage:"PRE_SERIALIZATION",result,text:null});'));
 ck("control.candidate_custody_before_limits",program.indexOf('retain({stage:"SERIALIZED_CANDIDATE",result,text});')<program.indexOf('ck(text.length<=limits.max_output_bytes,"OUTPUT_LIMIT");'));
 ck("control.serialization_deadline",program.includes('ck(text.length<=limits.max_output_bytes,"OUTPUT_LIMIT");\n    checkTime();'));
 ck("control.finalization_gate",program.includes("adoptable:complete && finalFailure===null"));
 eq("driver.source01_pin",pin(H.pin(oldDriver)),pin(di.original));eq("driver.source02_pin",pin(H.pin(driver)),pin(di.current));
 let dForward=oldDriver,dBack=driver;
 for(let n=0;n<di.operations.length;n++){const op=di.operations[n];eq("driver.inverse."+n+".old_unique",dForward.split(op.before).length-1,1);eq("driver.inverse."+n+".new_unique",dBack.split(op.after).length-1,1);dForward=dForward.replace(op.before,op.after);dBack=dBack.replace(op.after,op.before);}
 eq("driver.whole_forward",dForward,driver);eq("driver.whole_reverse",dBack,oldDriver);
 const expectedBoundary={...oldBoundary,driver:boundary.driver,retention:boundary.retention};
 eq("driver.boundary_only_two_fields",boundary,expectedBoundary);
 ck("driver.consume_and_entry_gate",driver.includes('state.consumed===true && state.entered!==true')&&driver.indexOf('state.entered=true;state.original_calls=1;')<driver.indexOf('out=evaluate(input,cache'));
 for(const phrase of[
  'release.status==="PARENT_RELEASED_SINGLE_FIXED_EVALUATION"','release.authorized_calls===1',
  'consumed.status==="CONSUMED_BEFORE_INVOCATION"','consumed.request_ordinal===1',
  'pinEq(H.pin(payload.release_text),consumed.release)',
  'pinEq(H.pin(payload.boundary_text),release.boundary)',
  'pinEq(H.pin(payload.driver_text),release.driver)',
  'pinEq(H.pin(payload.program_text),boundary.program)',
  'pinEq(H.pin(payload.input_text),boundary.input)',
  'pinEq(H.pin(payload.cache_text),boundary.saved_cache)',
  'pinEq(H.pin(payload.driver_text),boundary.driver)'
 ])ck("driver.binding."+phrase,driver.includes(phrase));
 eq("driver.evaluator_call_count",(driver.match(/out=evaluate\(input,cache,snapshot=>record\(snapshot\)\);/g)||[]).length,1);
 ck("driver.no_loop_retry",!/\b(?:for|while)\s*\(/.test(driver)&&driver.includes("retries:0"));
 ck("driver.preentry_wall",driver.includes('ck(Date.now()-started<boundary.limits.total_wall_ms,"PRE_ENTRY_WALL_LIMIT");'));
 ck("driver.retention_provisional",driver.includes('post_retention_checked:false')&&driver.includes('adoption_status:"PROVISIONAL_BEFORE_FINAL_RETENTION"'));
 ck("driver.post_retention_observation",driver.indexOf("const after_retention_ms=Date.now()-started;")>driver.indexOf('record({stage:"FINAL_OUTCOME"'));
 ck("driver.authoritative_return",driver.includes("post_retention_checked:true")&&driver.includes("adoptable:final.adoptable===true&&after_retention_ms<=boundary.limits.total_wall_ms")&&driver.includes('"POST_RETENTION_WALL_LIMIT":final.driver_failure'));
 eq("driver.boundary_limits",boundary.limits,{evaluator_wall_ms:15000,total_wall_ms:30000,max_nodes:21973,max_bit_obligations:21930,max_context_witnesses:26112,output_utf8_bytes:134217728});
 eq("driver.boundary_scope",boundary.scope,{roots:43,linked_contexts:102,source_phase:45,terminal_phase:53,inlets:[0,1],frozen_old87_records:3912});
 eq("driver.nonreplay",[boundary.authorized_calls,boundary.old_query_replays,boundary.native_calls],[1,0,0]);
 eq("api.retained_count",api.records.length,41);eq("api.whole_sources",api.whole_sources.length,17);
 const whole=new Map(api.whole_sources.map(s=>[s.path,s])),byteCache=new Map();
 for(const s of api.whole_sources){eq("api.source."+s.module,pin(H.pin(s.text)),pin(s.pin));byteCache.set(s.path,H.utf8(s.text));}
 for(let n=0;n<api.records.length;n++){
  const r=api.records[n],source=whole.get(r.source_file),bs=byteCache.get(r.source_file),fb=H.utf8(r.full);
  ck("api."+n+".source_exists",!!source);
  if(!source)continue;
  eq("api."+n+".source_pin",pin(r.source),pin(source.pin));
  eq("api."+n+".physical_module",r.module,source.module);
  eq("api."+n+".reconstruction",r.type+r.separator+r.body,r.full);
  for(const part of["full","type","body"])eq("api."+n+"."+part+"_pin",pin(H.pin(r[part])),pin(r[part+"_pin"]));
  ck("api."+n+".byte_span",r.end_byte-r.start_byte===fb.length&&fb.every((v,j)=>bs[r.start_byte+j]===v),{qualified_name:r.qualified_name,start:r.start_byte,end:r.end_byte});
 }
 const context=get("source/Terminal22Selected16FreshPhase45PartitionContext.lean.txt").text;
 for(const phrase of["(hw15 : 15≤width)","(code : Fin 8)","(hremaining : code.val/2=1)","highCarry (b+22)","2*highCarry (b+23)","4*highCarry (b+24)","hsrc","caps_residual24_endpoint45"])
  ck("actual.context."+phrase,context.includes(phrase));
 ck("actual.guard_symbolic",get("source/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdResidualThrough53Guards.lean.txt").text.includes("∀ s : Nat, 46≤s → s≤53"));
 ck("actual.no_code1_replacement",!program.includes("code:input.context_table")&&program.includes("Actual Fin8/code.val/2=1 context remains in the source consumer."));
 ck("actual.guard53_obligation",get("reference/ShorterGuardSupport.lean.txt").text.includes("s≤53")&&get("reference/ShorterGuardSupport.lean.txt").text.includes("· exact g53"));
 const failed=checks.filter(c=>c.status==="FAIL");
 return{schema:"p196-fresh43-independent-source-input-cache-control-comparison-v1",
  status:failed.length?"FINDINGS_RETAINED_NOT_RELEASED":"FULL_SOURCE_INPUT_CACHE_CONTROL_PEER_PASS_NOT_INVOKED",
  counts:{checks:checks.length,pass:checks.length-failed.length,failed:failed.length,author_paths:73,roots:43,linked_contexts:102,cache_records:3912,original_edges:3912,retained_apis:41,retained_full_sources:17,whole_program_inverse_regions:1+iv.suffix_edits.length,driver_inverse_regions:di.operations.length},
  checks,operations:{subject_calls:0,physical_predicate_calls:0,guard_calls:0,old_query_replays:0,native_calls:0,host_probes:0},
  qualifications:["Driver SOURCE02 closes the observed final-retention deadline gap. Only its returned post_retention_checked=true outcome may be adopted.",
   "Immutable consumed-marker creation/full-readback and the bound integrity helper remain caller obligations before exactly one future call.",
   "Limits are cooperative V8 wall/output bounds with finite state/edge/witness caps; no host RSS or hard-process limit is claimed.",
   "Saved cache values were compared with original recorded values only. No arithmetic/guard/transition or prior membership calculation was repeated.",
   "A finalization failure leaves preserved raw candidate data unadopted even if its internal algorithm status is COMPLETE.",
   "Actual finite/source consumers retain SAME rows/caps/base/width15/h27/h36/Fin8 and code.val/2=1; they remain source-only."]};
}
