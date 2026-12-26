function reviewAppendLayerData(){
 const pin=eval("("+load("rootTextPinsFastHelper")+")"),m=load("c22AppendLayerManifest"),old=load("c22AppendLayerOldRegistry"),neu=load("acceptedCap357Registry"),map=load("c22AcceptedModuleMap"),bundle=load("c22AppendLayerBundle"),prior=load("c22AppendLayerPartialIndependentReview"),checks=load("c22AppendLayerRootDataChecks").slice();
 const roots={c17:load("rootOriginal17Admission"),c19:load("c19RootAdmission"),c20_repeated_ten:load("c20RepeatedTenAdmission"),c20_prefix:load("c20PrefixAdmission")};
 const rootBodies={c17:load("rootOriginal17AdmissionBody"),c19:load("c19RootAdmissionBody"),c20_repeated_ten:load("c20RepeatedTenAdmissionBody"),c20_prefix:load("c20PrefixAdmissionBody")};
 const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x);
 const eq=(a,b)=>canon(a)===canon(b);
 const ck=(check,pass,detail={})=>{checks.push({check,pass:!!pass,...detail});if(!pass){store("c22AppendLayerRootDataChecks",checks);throw Error(check+" "+JSON.stringify(detail));}};
 const pp=(a,b)=>["blob","sha256","bytes"].every(k=>a?.[k]===b?.[k]);
 ck("old_registry_exact_pins",pp(pin(load("c22AppendLayerOldRegistryBody")),m.base.registry));
 ck("new_registry_exact_pins",pp(pin(load("acceptedCap357RegistryBody")),m.new_registry));
 ck("new_module_map_exact_pins",pp(pin(load("c22AcceptedModuleMapBody")),m.accepted357_module_map));
 ck("old345_new357",old.count===345&&old.pairs.length===345&&neu.count===357&&neu.pairs.length===357);
 ck("all_old345_records_and_order_exact",JSON.stringify(old.pairs)===JSON.stringify(neu.pairs.slice(0,345)));
 ck("original345_to357_order",eq(m.pairs.map(p=>p.module),neu.pairs.slice(345).map(p=>p.module)));
 ck("partial_review_source_bound",pp(prior.source,m.base.layer_helper)===false&&pp(prior.source,load("c22AppendLayerHelperPins")));
 ck("partial_review_complete_source_checks",prior.source_read_boundary.all459_lines_read&&prior.completed_source_check_count===42&&prior.source_read_boundary.source_audit.checks.every(x=>x.pass===true));
 ck("partial_review_complete_manifest_checks",prior.completed_manifest_check_count===67&&prior.completed_manifest_and_literal_checks.checks.every(x=>x.pass===true));
 ck("partial_reused_exact_eight_members",prior.decoded_member_boundary.completed_members===8&&prior.decoded_member_boundary.completed_raw_bytes===11982056);
 ck("all24_members_and_bytes",load("c22AppendLayerAll24Members").length===24&&load("c22AppendLayerAll24Members").reduce((n,r)=>n+r.pin.bytes,0)===15760263);
 ck("fresh16_members_and_bytes",load("c22AppendLayerFresh16Members").length===16&&load("c22AppendLayerFresh16Members").reduce((n,r)=>n+r.pin.bytes,0)===3778207);
 ck("whole_bundle_exact",pp(load("c22AppendLayerBundlePins"),m.bundle)&&Object.keys(bundle.files).length===24);
 const modules=new Set(neu.pairs.map(p=>p.module)),memberMap=new Map(load("c22AppendLayerAll24Members").map(r=>[r.path,r]));
 ck("registry_modules_unique",modules.size===357);
 ck("module_map_exact_module_set",eq(Object.keys(map).sort(),[...modules].sort()));
 let cursor=345,pairCursor=0,previous=m.base.registry,totalBytes=0,endpoints=[],stageCount=0;
 const specRows=[],memberRows=[],stageRows=[],projectEdges=[];
 for(let ai=0;ai<m.admission_specs.length;ai++){
  const spec=m.admission_specs[ai],r=roots[spec.id],ctx={admission:spec.id};
  ck("admission_ID_order",spec.id===["c17","c19","c20_repeated_ten","c20_prefix"][ai],ctx);
  ck("admission_exact_raw_pins",pp(pin(rootBodies[spec.id]),spec.pin),ctx);
  ck("admission_exact_schema_status",r.schema===spec.schema&&r.status===spec.status,ctx);
  ck("admission_exact_before_chain",eq(r[spec.registry_before_key],previous)&&eq(spec.registry_before,previous),ctx);
  ck("admission_exact_after_chain",eq(r[spec.registry_after_key],spec.registry_after),ctx);
  ck("admission_exact_key_variants",spec.registry_before_key===(ai===0?"registry_before":"prior_registry")&&spec.registry_after_key===(ai===0?"registry_after":"accepted_registry")&&spec.candidate_key===(ai===0?"completed_candidates":"accepted")&&spec.checks_key===(ai===0?"root_checks":"admission_checks")&&spec.check_pass_key===(ai===0?"pass":"passed"),ctx);
  ck("admission_exact_counts",spec.old_count===cursor&&spec.added_pairs===[3,2,2,5][ai]&&spec.new_count===cursor+spec.added_pairs&&spec.added_files===2*spec.added_pairs,ctx);
  ck("admission_original_checks",r.root_check_count===spec.root_check_count&&r.root_check_count===[161,1188,430,519][ai]&&r[spec.checks_key].length===spec.local_check_count&&r[spec.checks_key].every(c=>c[spec.check_pass_key]===true),ctx);
  ck("admission_independent_authority",r[spec.independent_count_key]===spec.independent_check_count&&eq(r.independent_review,spec.independent_review),ctx);
  for(const [k,v]of Object.entries(spec.required_fields))ck("admission_required_field",eq(r[k],v),{...ctx,field:k});
  const items=r[spec.candidate_key],original=ai===0?r.original:r,scope=ai===0?343:345;let subtotal=0,epcount=0;
  ck("admission_exact_successful_pairs",items.length===spec.added_pairs,ctx);
  ck("original_frozen_input_scope",spec.original_fixed_pairs===scope&&spec.original_fixed_files===2*scope,ctx);
  for(const item of items){
   const p=m.pairs[pairCursor],reg=neu.pairs[cursor],c={module:p.module,admission:spec.id};
   ck("pair_exact_original_Root_record",eq(p.complete_root_record,item),c);
   ck("pair_exact_registry_record",eq(p.registry_record,reg)&&p.module===item.module&&p.module===reg.module,c);
   ck("pair_exact_admission_group_index",p.admission_id===spec.id&&eq(p.root_admission,spec.pin)&&p.group===item.group&&p.index===item.index,c);
   ck("pair_original_scope_identity",p.original_source===original.source_commit&&p.original_run_id===original.run_id&&p.original_attempt===original.attempt&&p.original_attempt===1&&p.original_fixed_pairs===scope&&p.original_fixed_files===scope*2,c);
   ck("pair_exact_imports",eq(p.imports,item[ai===0?"source_imports":"imports"])&&eq(p.imports,map[p.module].imports),c);
   for(const kind of ["source","object"]){
    const q=p[kind],rmem=item[kind],portable=bundle.files[q.path],decoded=memberMap.get(q.path),ext=kind==="source"?".lean":".olean",pre=kind==="source"?"sources/":"lib/";
    ck("member_exact_path",q.path===pre+p.module.replaceAll(".","/")+ext&&rmem.path==="gate/payload/"+q.path&&q.original_path===rmem.path,{...c,kind});
    ck("member_exact_Root_binding",eq(q.original_root_member,rmem)&&pp(q,rmem)&&rmem.mode==="100644"&&q.mode===292,{...c,kind});
    ck("member_exact_portable_metadata",portable&&pp(portable,q)&&portable.module===p.module&&portable.kind===kind&&portable.admission_id===spec.id&&portable.group===p.group&&portable.index===p.index&&portable.original_input_pairs===scope&&portable.original_record_path===rmem.path&&eq(portable.root_admission,spec.pin)&&portable.encoding==="zlib-base64"&&portable.mode===292,{...c,kind});
    ck("member_exact_decoded_binding",decoded&&pp(decoded.pin,q)&&decoded.module===p.module&&decoded.kind===kind&&decoded.original_input_pairs===scope&&eq(decoded.original_compact,portable.original_compact),{...c,kind});
    ck("member_registry_and_module_map",q.sha256===reg[kind+"_sha256"]&&q.sha256===map[p.module][kind+"_sha256"]&&q.bytes===map[p.module][kind+"_bytes"],{...c,kind});
    subtotal+=q.bytes;memberRows.push({module:p.module,kind,pin:{blob:q.blob,sha256:q.sha256,bytes:q.bytes},independent_byte_check:prior.decoded_member_boundary.eight_raw_records.some(x=>x.path===q.path)?"construction_partial_review":"root_remaining16"});
   }
   const src=load("c22AppendLayerSourceTexts")[p.source.path],imps=[...src.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(x=>x[1]);
   ck("source_exact_declared_imports",eq(imps,p.imports),c);
   for(const dep of imps.filter(x=>x.startsWith("P196."))){ck("import_present_in357",modules.has(dep),{...c,dependency:dep});projectEdges.push({module:p.module,dependency:dep});}
   const t=load("c22AppendLayerOriginalTarget_"+p.module),tp=pin(load("c22AppendLayerOriginalTarget_"+p.module+"Body"));
   ck("target_exact_original_pins",pp(tp,p.original_target)&&pp(p.original_target,item[ai===0?"target_receipt":"original_target"]),c);
   ck("target_complete_original_success",t.status==="passed"&&t.module===p.module&&t.source_sha256===p.source.sha256&&t.object_sha256===p.object.sha256&&t.source_unchanged===true&&t.object_unchanged===true&&t.object_unchanged_after_replay===true&&t.strict_object_and_replayed_object_identical===true,c);
   ck("target_exact_endpoints_and_axioms",eq(t.endpoints,p.endpoints)&&eq(t.axioms,p.axioms)&&eq(p.endpoints,item.endpoints)&&eq(p.axioms,item.axioms)&&eq(t.build_axioms,t.axioms),c);
   ck("only_standard_axioms",Object.keys(p.axioms).length===p.endpoints.length&&p.endpoints.every(e=>eq(p.axioms[e],["propext","Classical.choice","Quot.sound"])),c);
   for(let j=0;j<3;j++){
    const stage=p.original_stages[j],actual=t[["build","replay","endpoint_audit"][j]],sp=pin(JSON.stringify(actual,null,2)+"\n"),sc={...c,stage:stage.name};
    ck("stage_receipt_exact_original_serialization",pp(sp,stage.receipt),sc);
    ck("stage_exact_original_command_and_status",eq(stage.original_command,actual.command)&&actual.name===stage.name&&actual.status==="passed"&&actual.exit_code===0&&actual.wall_timeout===false&&stage.exit_code===0,sc);
    ck("stage_exact_log_binding",actual.log_sha256===stage.log.sha256&&actual.log.endsWith("/"+stage.name+".log")&&stage.log.path==="gate/"+stage.name+".log"&&stage.receipt.path==="gate/"+stage.name+".json",sc);
    for(const k of ["cpu_limit_seconds","wall_limit_seconds","address_space_limit_bytes","LEAN_NUM_THREADS"])ck("stage_original_resource_limit",actual[k]===stage.strict_limit_observation[k]&&actual[k]==={cpu_limit_seconds:1200,wall_limit_seconds:1210,address_space_limit_bytes:8589934592,LEAN_NUM_THREADS:"1"}[k],{...sc,field:k});
    if(j!==1)ck("stage_strict_warning_gate",actual.command.includes("-DwarningAsError=true")&&actual.command.includes("-j1"),sc);
    else ck("stage_official_same_module_replay",actual.command.length===2&&actual.command[0].endsWith("/lean4checker")&&actual.command[1]===p.module,sc);
    stageRows.push({module:p.module,name:stage.name,receipt:sp,exit_code:actual.exit_code,log:stage.log,original_command:actual.command,resource_limits:stage.strict_limit_observation});
    stageCount++;
   }
   endpoints.push(...p.endpoints);epcount+=p.endpoints.length;cursor++;pairCursor++;
  }
  ck("admission_exact_raw_and_endpoint_totals",subtotal===spec.added_raw_member_bytes&&epcount===spec.added_endpoint_symbols,ctx);
  specRows.push({id:spec.id,pin:spec.pin,old_count:spec.old_count,new_count:spec.new_count,pairs:spec.added_pairs,raw_bytes:subtotal,endpoints:epcount,original_fixed_pairs:scope});
  totalBytes+=subtotal;previous=r[spec.registry_after_key];
 }
 ck("exact_final_registry_chain",cursor===357&&pairCursor===12&&eq(previous,m.new_registry));
 ck("exact36_original_stage_bindings",stageCount===36);
 ck("exact26_unique_endpoint_bindings",endpoints.length===26&&new Set(endpoints).size===26);
 ck("exact24_new_members_total",totalBytes===15760263&&m.member_count===24&&m.raw_member_bytes===15760263&&m.final_member_count===714&&m.final_raw_member_bytes===247258796&&m.base_raw_member_bytes===231498533);
 for(const r of neu.pairs){ck("complete357_module_metadata_hash_binding",map[r.module].source_sha256===r.source_sha256&&map[r.module].object_sha256===r.object_sha256,{module:r.module});}
 ck("raw357_module_metadata_sum",Object.values(map).reduce((s,r)=>s+r.source_bytes+r.object_bytes,0)===247258796);
 ck("frozen_C21_excluded",m.C21_results_consumed===false&&m.frozen_C21_345_inputs_unchanged===true);
 ck("no_proof_or_acceptance_added",m.accepted_proof_rebuilds===0&&m.proof_invocations===0&&m.hydration_invoked===false);
 store("c22AppendLayerRootDataChecks",checks);store("c22AppendLayerRootAdmissionBindings",specRows);store("c22AppendLayerRootMemberBindings",memberRows);store("c22AppendLayerRootStageBindings",stageRows);store("c22AppendLayerRootProjectEdges",projectEdges);
 return{checks:checks.length,all_pass:checks.every(x=>x.pass),members:memberRows.length,stageCount,rawBytes:totalBytes,endpointCount:endpoints.length};
}
