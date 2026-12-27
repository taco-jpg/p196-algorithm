function(S,F,H,make,I) {
 const clone=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const clean=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),file=k=>I.files[k],J=k=>JSON.parse(file(k).raw);
 const C=S.constants,{alias,json,check,need}=make(S,F,H);
 const A=J("source_API"),Q=J("review_request.json"),M=J("source_manifest.json"),inventory=J("import_inventory.json"),endpoints=J("endpoint_statements.json"),readback=J("Root_API/source_path_readback.json");
 need(S.completed_stages.length===0&&S.checks.length===1&&S.checks[0].id==="new_parent_49_source_paths_bind_genuine_Root_readback"&&S.checks[0].pass===false,"Exact failed-only continuation");
 S.constructor_data_invocations++;
 S.failures=clone(S.checks.filter(x=>!x.pass));
 const parentFiles=M.files.map(p=>({path:p.path,...clean(p)}));
 for(const key of M.excluded_control_files)parentFiles.push({path:key,...clean(file(key).pin)});
 parentFiles.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const observed=new Map(readback.comparisons.map(x=>[x.path,x]));
 const controlPins=M.excluded_control_files.map(key=>({path:key,from_saved_raw:H.pin(file(key).raw),previously_fetched_pin:clean(file(key).pin)}));
 const controlsExact=controlPins.length===2&&controlPins.every(x=>eq(x.from_saved_raw,x.previously_fetched_pin));
 check("new_parent_49_source_paths_with_exact_saved_control_hashes",readback.commit===C.source_commit&&readback.tree===C.source_tree&&readback.complete_scope===true&&readback.path_count===49&&parentFiles.length===49&&observed.size===49&&controlsExact&&parentFiles.every(p=>{
  const r=observed.get(p.path);
  return r&&r.exact===true&&r.git_blob===p.git_blob&&r.bytes===p.bytes&&
   (r.sha256===p.sha256||(r.sha256===undefined&&M.excluded_control_files.includes(p.path)&&controlPins.some(x=>x.path===p.path&&x.from_saved_raw.sha256===p.sha256)));
 }),{source_commit:C.source_commit,Root_readback:file("Root_API/source_path_readback.json").pin,controls_with_direct_saved_raw_SHA256:controlPins,old_Root_comparisons_replayed:0});
 S.resolved_failures=[{failed_id:S.failures[0].id,resolved_by:"new_parent_49_source_paths_with_exact_saved_control_hashes",cause:"The genuine Root path readback intentionally has no SHA256 on its two excluded controls; the exact saved Git raw bodies supply those hashes.",accepted_source_modified:false,old_checks_replayed:0}];
 for(const p of parentFiles)alias("history/current_sample_facts_source/"+p.path,p);
 S.parent_inventory_pin=json("history/parent_source_inventory.json",{schema:"p196-native-sample-facts-original-source-inventory-v1",commit:C.source_commit,prefix:C.source_prefix,files:parentFiles,
  source_bytes_unchanged:true,source_only:true,current_protected_source_snapshot:C.runtime+"/reviewed_input/NativeSampleFactsCertificate.lean.txt",
  parent_copy_target:C.runtime+"/prepared_source/NativeSampleFactsCertificate.lean.txt",distinct_snapshot_and_parent_copy_destinations:true});
 const rq=Q.required_review_fields;
 check("new_current_source_API_51_requested_fields_exact",Object.keys(rq).length===51&&Object.entries(rq).every(([k,v])=>eq(A[k],v))&&A.reviewed_commit===C.source_commit&&A.reviewed_tree===C.source_tree&&A.current_source_comparisons===22&&A.current_comparisons_all_pass===true&&A.semantic_obligations===10&&A.unresolved_findings.length===0,{source_review:file("source_API").pin,request:file("review_request.json").pin,fields:51,prior22_and10_not_replayed:true});
 check("new_current_inventory_reuses_exact_38_donor_rows",eq(inventory.accepted_modules,F.modules)&&inventory.accepted_modules.length===38&&inventory.pending_modules.length===1&&inventory.required_dependency_modules===39&&inventory.prospective_total_module_closure===40,{new_source_frozen_inventory:file("import_inventory.json").pin,donor_inventory:F.mapping["compile_source/harness/import_inventory.json"],inherited_proof_replays:0});
 check("new_two_endpoints_match_current_accepted_API",endpoints.endpoint_count===2&&eq(endpoints.endpoints.map(x=>x.name),S.endpoints)&&S.endpoints.length===2&&endpoints.endpoints.every(x=>typeof x.statement==="string"),{endpoints:file("endpoint_statements.json").pin,source_review:file("source_API").pin});
 const oldEndpoint=JSON.parse(F.bodies[F.mapping["compile_source/harness/endpoint_plan.json"].git_blob]);
 Object.assign(oldEndpoint,{schema:"p196-native-sample-facts-certificate-endpoint-plan-v1",module:C.module,namespace:C.namespace,endpoint_count:2,
  endpoints:endpoints.endpoints.map(x=>({name:x.name.split(".").pop(),qualified_name:x.name,full_statement:x.statement,compiled:false,official_audited:false})),
  source:clean(S.source_pin),actual_axioms:null,actual_object:null,actual_compile_receipt:null,actual_official_receipt:null,execution_authorized:false});
 S.endpoint_pin=json("compile_source/harness/endpoint_plan.json",oldEndpoint);
 S.donor_descriptors={};
 for(const[name,path]of [["plan","plan.json"],["inventory","compile_source/harness/import_inventory.json"],["requirements","requirements.json"],["checkout_index","checkout_payload_index.json"],["source_manifest","source_manifest.json"]])
  S.donor_descriptors[name]=alias("reference/accepted_sample_unit_operations_metadata/"+name+".json",F.mapping[path]);
 S.snapshot_destination=C.root+"/"+C.runtime+"/reviewed_input/NativeSampleFactsCertificate.lean.txt";
 S.donor_counts=clone(F.counts);
 S.pending_full={module:S.pending_module.module,source:clone(S.pending_module.source),full_commit:null,full_record:null,object:null,compile_receipt:null,kernel_receipt:null,ordered_axioms:null};
 S.preparation_gate_pin=json("metadata/sample_facts_preparation_gate.json",{schema:"p196-sample-facts-preparation-awaiting-genuine-direct-FULL-v1",
  status:"SOURCE_LAYOUT_ONLY_PENDING_SAMPLE_UNIT_FULL",source:clean(S.source_pin),source_API:clean(S.api_pin),source_API_commit:C.source_API_commit,
  single_independent_Root_source_review:true,retained_donor_commit:F.commit,retained_donor_paths:Object.keys(F.mapping).length,
  genuine_FULL_imports:38,pending_FULL_imports:[S.pending_module.module],prospective_imports:39,target_closure:40,
  actual_direct_FULL:null,actual_direct_object:null,dispatch_finalized:false,preparation_complete:false,
  planned_compiles:1,planned_same_object_kernel:1,planned_fresh_audit:1,planned_endpoint_count:2,
  timeout_per_stage:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,
  source_only:true,execution_authorized:false,compiler_calls:0,original_calls:0,decoder_calls:0,old_validator_calls:0,ref_mutations:0,P196:"UNRESOLVED"});
 S.completed_stages.push("A_SOURCE_LAYOUT_AND_ACCEPTED_API_BOUND_PENDING_DIRECT_FULL");return S;
}