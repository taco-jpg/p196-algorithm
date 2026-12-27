function checkFresh18Contracts(p){
 const out=[],ck=(id,pass,detail={})=>out.push({id,pass:!!pass,...detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pe=(a,b)=>["git_blob","bytes","sha256"].every(k=>a?.[k]===b?.[k]);
 const s=p.program.text,d=p.driver.text,b=p.boundary.value,i=p.input.value,l=p.late.text,a=p.actual.text;
 for(const [key,r] of [["program",p.program],["input",p.input],["driver",p.driver],["cache_transport",p.transport],["integrity_helper",p.helper],["saved_cache",p.cache]])ck("boundary_"+key,pe(b[key],r.pin));
 ck("fixed_scope",eq(b.scope,{roots:18,linked_contexts:62,source_phase:53,terminal_phase:69,inlets:[0,1],frozen_late162_records:7454}));
 ck("fixed_input_limits",eq(i.limits,{wall_ms:15000,max_nodes:30000,max_bit_obligations:60000,max_context_witnesses:50000,max_output_bytes:134217728,max_prior_records:7454}));
 ck("fixed_driver_limits",eq(b.limits,{evaluator_wall_ms:15000,total_wall_ms:30000,max_nodes:30000,max_bit_obligations:60000,max_context_witnesses:50000,output_utf8_bytes:134217728}));
 ck("single_uninvoked_scope",b.authorized_calls===1&&b.old_query_replays===0&&b.native_calls===0&&b.status==="PREPARED_INDEPENDENT_PEER_REQUIRED_NOT_INVOKED");
 const snippets=[
 ["driver_consumed",d,'state.consumed===true && state.entered!==true'],
 ["driver_release",d,'release.status==="PARENT_RELEASED_SINGLE_FIXED_EVALUATION"'],
 ["driver_release_full_pin",d,'pinEq(H.pin(payload.boundary_text),release.boundary)'],
 ["driver_consumed_full_pin",d,'pinEq(H.pin(payload.release_text),consumed.release)'],
 ["driver_all_payloads",d,'pinEq(H.pin(payload.cache_text),boundary.saved_cache)'],
 ["driver_one_call_latch",d,'state.entered=true;state.original_calls=1;'],
 ["driver_unknown_preserved",d,'out={text:null,result:null,adoptable:false,execution_failure:String(error?.message||error)};'],
 ["driver_provisional_retention",d,'adoption_status:"PROVISIONAL_BEFORE_FINAL_RETENTION"'],
 ["driver_post_final_gate",d,'adoptable:final.adoptable===true&&after_retention_ms<=boundary.limits.total_wall_ms'],
 ["driver_no_retry",d,'original_calls:1,retries:0'],
 ["late_phase_loop",s,'for(let s=53;s<69;s++)'],
 ["both_bits",s,'for(const eta of [0,1])'],
 ["complete_source_contexts",s,'const before=[...node.contexts].sort((a,b)=>a-b);'],
 ["complete_edge_and_guard",s,'const carried=physical.value&&guard.value?before:[];'],
 ["all_contexts_transported",s,'for(const c of carried)'],
 ["full_frozen_record_copy",s,'raw=old.raw;dst=old.destination;physical=old.partial_edge;guard=old.target_guard;'],
 ["frozen_key",s,'const recordKey=nodeKey(s,node.prefix)+"|"+eta,old=oldByKey.get(recordKey);'],
 ["fresh_only_on_cache_miss",s,'}else{\n            cursor.origin="NEW_FRESH18_EVALUATION";enteredNew++;'],
 ["fresh_complete_partial_edge",s,'physical=partialEdgeParts(s,node.prefix,dst,eta,raw);'],
 ["fresh_full_head_guard",s,'guard=headGuardParts(s+1,dst);completedNew++;'],
 ["witness_does_not_filter_edges",s,'if(!target.witness.has(c))target.witness.set(c,node.witness.get(c).concat(edgeId));'],
 ["source_depth",s,'node.prefix.length===depth(s)'],
 ["destination_depth",s,'dst.length===depth(s+1)'],
 ["node_limit",s,'ck(nodes.length<limits.max_nodes,"NODE_LIMIT");'],
 ["edge_limit",s,'ck(attempted<limits.max_bit_obligations,"EDGE_LIMIT");'],
 ["complete_both_bits",s,'edges.length===2*nodes.filter(n=>n.phase<69).length'],
 ["complete_reuse_accounting",s,'enteredNew===completedNew && completedNew+reused===edges.length'],
 ["only_complete_classifies",s,'status:complete?(terminal_ids.length?"SURVIVES_THROUGH69":"DEAD_BY69"):"UNKNOWN_PARTIAL"'],
 ["witness_bound",s,'if(witnesses.length>=limits.max_context_witnesses)'],
 ["witness16",s,'if(!path || path.length!==16)'],
 ["before_serialization_saved",s,'retain({stage:"PRE_SERIALIZATION",result,text:null});'],
 ["serialized_candidate_saved",s,'retain({stage:"SERIALIZED_CANDIDATE",result,text});'],
 ["output_bytes",s,'ck(text.length<=limits.max_output_bytes,"OUTPUT_LIMIT");'],
 ["ascii_bytes",s,'ck(!/[^\\x00-\\x7f]/.test(text),"NON_ASCII_OUTPUT");'],
 ["finalization_fail_not_adopted",s,'adoptable:complete && finalFailure===null'],
 ["late_same_actual_carry",l,'(norm ((rows.getD (b+s) []).drop k).reverse\n        (scalarCarry (b+s))).2=true'],
 ["late53_78_only",l,'(s : Nat) (hs0 : 53≤s) (hs1 : s≤78)'],
 ["late_actual_inlet",l,'let c : Fin 2 := ⟨inward,Nat.lt_succ_of_le hf.1⟩'],
 ["late_head_domain",l,'decide (headDigit q∈headDomain s)'],
 ["actual_width15",a,'(hw15 : 15≤width)'],
 ["actual_Fin8",a,'(code : Fin 8)'],
 ["actual_h27",a,'(h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])'],
 ["actual_h36",a,'(h36 : (rows.getD (b+36) []).getD 4 0=13)'],
 ["actual_packed_eq",a,'(hcode : code.val=highCarry (b+22) (rows.getD (b+22) []) 12+\n      2*highCarry (b+23) (rows.getD (b+23) []) 12+\n      4*highCarry (b+24) (rows.getD (b+24) []) 12)'],
 ["actual_remaining",a,'(hremaining : code.val/2=1)'],
 ["actual_residual24",a,'(hsrc : (rows.getD (b+24) []).take 15∈Terminal22Selected16FreshPhase23Code1Residual.residual24Rows)']
 ];
 for(const [id,text,needle] of snippets)ck(id,text.includes(needle));
 ck("latch_before_subject",d.indexOf("state.entered=true")<d.indexOf("out=evaluate("));
 ck("one_subject_call",(d.match(/out=evaluate\(/g)||[]).length===1);
 ck("post_retention_clock",d.indexOf("const after_retention_ms=Date.now()-started;")>d.indexOf('record({stage:"FINAL_OUTCOME"'));
 ck("no_old_guard_extrapolation",!s.includes("oneGuardParts")&&!s.includes("terminal_domains"));
 const schedule=[];for(let t=53;t<69;t++){const k=13-Math.floor((t-21)/4),next=13-Math.floor((t+1-21)/4),adv=t%4===0?1:0;schedule.push({phase:t,k,target:next,advance:adv});ck("same_actual_depth_"+t,k>0&&next>0&&k<=15&&next===k-adv&&t<=78&&t+1<=79);}
 ck("no_cyclic_seam",160+69<240);
 return {schema:"p196-fresh18-independent-contract-comparison-v1",checks:out,schedule,summary:{checks:out.length,pass:out.filter(x=>x.pass).length,fail:out.filter(x=>!x.pass).length},subject_or_predicate_calls:0,host_or_native_calls:0};
}
