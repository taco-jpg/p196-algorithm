function checkRemaining97Emitter(bundle,H) {
  "use strict";
  const checks=[];
  const ck=(label,pass)=>{checks.push({label,pass:!!pass});if(!pass)throw new Error(label);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const s=bundle.current.text;
  ck("current_whole_identity",same(H.pin(s),bundle.current.pin));
  new Function(s);
  ck("javascript_parse_only",true);
  ck("single_exported_entry",s.startsWith("function emitRemaining97Lean(payload, H, retain) {")&&s.endsWith("}\n"));
  ck("no_network_host_or_subprocess",!/\b(?:fetch|require|process|child_process|XMLHttpRequest)\s*[.(]/.test(s));
  ck("no_original_evaluator_call",!/\bremaining97Phase53Through69\s*\(/.test(s));
  ck("no_runtime_dynamic_execution",!/\b(?:eval|Function)\s*\(/.test(s));
  ck("no_physical_recurrence_or_guard_call",!/\b(?:partialRaw|partialEdgeParts|sourceInlet53B|history55B|history56B|norm)\s*\(/.test(s));
  ck("no_admitted_lean_terms",!/\b(?:sorry|admit|native_decide)\b/.test(s+bundle.support.text));
  const required=[
    ["fixed_input","f090fabd808aa29397242c6299141840469b6357"],
    ["fixed_program","26a3eeb5a7023959dede252cb0c1f63bcc50aaa4"],
    ["fixed_driver","3cb15369a790ac5f391b7131b2cd06489de61ec3"],
    ["fixed_boundary","5f85e7fed24b4df333e25e0c876ac545a61cf3dd"],
    ["fixed_defs","9b066470aec655cc5fa2bed22ec2287a9f692633"],
    ["fixed_consumer","8621505b6493bf6cb368a0afb31cfeaf03518a75"],
    ["fixed_support","ad5d2367f99a7f5088b8e3fe7dfde854a5cdcf2a"],
    ["fixed_canonical_rows","b9cec3d32cbc90df810739f1ba371b8db809aa49"],
    ["complete_gate",'r.status==="COMPLETE"'],
    ["source_authorization",'release.status==="RELEASED_SOURCE_PROJECTION_ONLY"'],
    ["original_single_call","release.original_calls===1 && release.retries===0"],
    ["post_retention_gate","release.adoptable===true && release.post_retention_checked===true"],
    ["emitter_identity_gate","pinEq(release.emitter,emitterPin)"],
    ["full_context_table","eq(r.context_table,input.context_table)"],
    ["canonical_input_order","eq(JSON.parse(retainedMatch[1]),input.roots.map(x=>x.prefix))"],
    ["both_bits","outgoing[n.id].has(0) && outgoing[n.id].has(1)"],
    ["root_union_equality",'check("same_root_propagation"'],
    ["saved_history_before_crop","const h=n.phase===53?{z:g.z,u:g.u}:n.phase<56?n.history:null;"],
    ["negative_terminal_empty",'check("dead69_empty",phasePools[12].dead.length===0)'],
    ["phase57_dedup_start","for(let s=57;s<=69;s++)"],
    ["tree_rows_bound","tree_rows: 16"],
    ["window_rows_bound","window_rows: 2"],
    ["proof_group_bound","proof_parts_per_module: 32"],
    ["literal_group_bound","tree_parts_per_module: 32"],
    ["forest_helper_bound","if(weight(t)<=31)return forestTerm(t);"],
    ["explicit_empty_step_import",'addModule(suffix,[STEM+"Data","P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",...groupModules],body,prints);'],
    ["window_explicit_unfold","unfold windowClaim"],
    ["step_explicit_unfold","unfold forestStepClaim"],
    ["ordinary_kernel_proofs","decide +kernel"],
    ["source_cover_all_rows","source_partition_checked"],
    ["full_uses_dead_steps","PrefixTreeForest.extend_right"],
    ["reuse_existing_transport",'.caps_endpoint69 srcs53 fullCertificate width rows hc b hb hw5 hentry'],
    ["same_caps_width5","(hw5 : 5 ≤ width)"],
    ["explicit_dead_exclusion",'.caps_empty69_excluded dead53 deadCertificate dead69_empty'],
    ["preserved_survivors","Every saved phase69 survivor remains unresolved beyond69."],
    ["no_global_empty_assumption","if(liveIds.length===0)"],
    ["authoritative_return","return {...outcome,post_retention_checked:true,elapsed_ms:Date.now()-started};"],
    ["provisional_retention",'stage:"EMISSION_PROVISIONAL_BEFORE_FINAL_RETENTION"'],
    ["failure_retention",'status:"EMISSION_FAILED_PARTIAL_SOURCES_RETAINED"'],
    ["fixed_file_limit","max_file_bytes: 262144"],
    ["fixed_total_limit","max_total_bytes: 67108864"],
    ["fixed_time_limit","wall_ms: 60000"],
    ["complete_source_api","records:generatedOwn,public_semantic_mapping:declarations"],
    ["private_name_qualification","private qualified names are source spellings"]
  ];
  for(const [name,t]of required)ck(name,s.includes(t));
  for(const st of bundle.history) {
    let t=st.before.text;
    for(const op of st.operations) {
      ck("unique_forward:"+st.name+":"+op.label,t.split(op.before).length===2);
      t=t.replace(op.before,op.after);
    }
    ck("whole_forward:"+st.name,t===st.after.text);
    for(const op of [...st.operations].reverse()) {
      ck("unique_reverse:"+st.name+":"+op.label,t.split(op.after).length===2);
      t=t.replace(op.after,op.before);
    }
    ck("whole_reverse:"+st.name,t===st.before.text);
  }
  const texts=new Map(bundle.source_texts.map(x=>[x.pin.git_blob,x]));
  texts.set(bundle.support.pin.git_blob,bundle.support);
  for(const x of texts.values())ck("whole_source:"+x.pin.git_blob,same(H.pin(x.text),x.pin));
  for(const r of [...bundle.api.support_own,...bundle.api.called]) {
    const x=texts.get(r.source.git_blob);
    ck("source_available:"+r.qualified_name,!!x);
    ck("reconstruction:"+r.qualified_name,r.type+r.separator+r.body===r.full);
    ck("full_pin:"+r.qualified_name,same(H.pin(r.full),r.full_pin));
    ck("type_pin:"+r.qualified_name,same(H.pin(r.type),r.type_pin));
    ck("body_pin:"+r.qualified_name,same(H.pin(r.body),r.body_pin));
    const full=H.utf8(r.full),whole=H.utf8(x.text).slice(r.span.start_byte,r.span.end_byte);
    ck("byte_interval:"+r.qualified_name,full.length===whole.length&&full.every((v,i)=>v===whole[i]));
  }
  ck("three_new_support_theorems",bundle.api.support_own.length===3);
  ck("forty_complete_called",bundle.api.called.length===40);
  ck("complete_javascript_entry",bundle.api.javascript.full===s);
  return {schema:"p196-remaining97-emitter-static-comparison-v1",checks,
    counts:{passed:checks.length,failed:0,new_support_theorems:3,complete_called:40},
    javascript:"PARSE_ONLY_PASS",emitter_invocations:0,query_calls:0,
    physical_guard_evaluations:0,lean_calls:0};
}
