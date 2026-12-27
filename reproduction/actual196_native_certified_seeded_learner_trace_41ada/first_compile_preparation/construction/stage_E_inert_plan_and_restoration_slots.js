function constructCertifiedStageE(load,store,H){
 const U=Function(load("CST:constructorHelper"))()(load,store,H),{C,D,json,put,check,need,clone}=U;
 const inv=load("CST:inventory"),donorReq=json("donor/requirements.json"),oldPlan=json("donor/plan.json"),source=load("CST:pin:source");
 const prefix="/workspace/scratch/41adaf5a294f/"+C.runtime,base="/workspace/scratch/41adaf5a294f/";
 const oldNames=new Set(json("donor/compile_source/harness/import_inventory.json").modules.map(r=>r.module));
 const addedModules=inv.modules.filter(r=>!oldNames.has(r.module));
 const slots=[];
 function add(path,pin,kind,reason=null){slots.push({path,pin:pin??null,kind,status:pin?"EXACT_IMMUTABLE_INPUT":"PENDING_FINAL_EXACT_BYTES",pending_reason:reason});}
 for(const row of addedModules)for(const kind of ["source","object"])add(base+row[kind],row[kind+"_sha256"]?{bytes:row[kind+"_bytes"],sha256:row[kind+"_sha256"],git_blob:row[kind+"_git_blob"]}:null,"imported_"+kind,row[kind+"_sha256"]?null:"Mixed has not produced a genuine accepted object.");
 for(const d of load("CST:dependencyBindings"))add(prefix+"/accepted_dependencies/"+d.path.split("/").pop(),d.genuine_full?{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}:null,"Root_FULL_record",d.genuine_full?null:"Genuine final Root FULL record has not been supplied.");
 add(prefix+"/reviewed_input/"+C.name+".lean.txt",source,"reviewed_source_copy");
 add(prefix+"/source_api_review.json",load("CST:pin:peer_API"),"independent_source_API");
 add(prefix+"/accepted_dependencies/Root_source_API_adoption.json",load("CST:pin:Root_API"),"Root_source_API");
 add(prefix+"/accepted_dependencies/import_inventory.json",null,"final_bound_inventory","The 44-row fully bound inventory must be rendered after both missing FULL records.");
 add(prefix+"/accepted_dependencies/endpoint_plan.json",load("CST:endpointPin"),"endpoint_plan");
 add(prefix+"/accepted_imports.json",null,"final_accepted_import_receipt","Requires all 44 genuine FULL pairs, including the missing Mixed object.");
 const oldPaths=new Set(donorReq.destinations.map(r=>r.path));
 check("E new restoration slot paths unique and additive",new Set(slots.map(s=>s.path)).size===slots.length&&slots.every(s=>!oldPaths.has(s.path)),{old_paths:oldPaths.size,addition_slots:slots.length},null);
 check("E five imported additions represented by ten physical slots",addedModules.length===5&&slots.filter(s=>s.kind.startsWith("imported_")).length===10,addedModules.map(r=>r.module),null);
 const incomplete=slots.filter(s=>!s.pin),layout={
  schema:"p196-certified-prospective-restoration-slot-layout-v1",status:"INCOMPLETE_EXACT_PIN_LAYOUT_NO_RESTORATION",
  unchanged_donor:{commit:D.commit,requirements:load("CST:pin:donor/requirements.json"),paths:126,payloads:122,checkout_entries:92},
  original_destinations:donorReq.destinations,original_contents:donorReq.contents,
  additions:slots,addition_slot_count:slots.length,prospective_path_slots:donorReq.destinations.length+slots.length,
  unresolved_pin_slots:incomplete.map(s=>s.path),unresolved_pin_slot_count:incomplete.length,
  final_bound_requirements:null,final_payload_count:null,final_checkout_count:null,final_checkout_total_bytes:null,final_checkout_maximum_bytes:null,final_checkout_tree:null,
  target_object_in_restoration:false,target_installed_source_in_prior_map:false,execution_authorized:false,source_only:true,
  note:"Path slots are exact proposed destinations. They are not a bound requirements file. Full counts, sums, maxima and all executable literals must be derived from the completed final data before review."
 };
 const layoutPin=put("metadata/prospective_restoration_slots.json",layout);store("CST:restorationLayout",layout);
 const query="import "+C.module+"\n#print axioms "+C.endpoints[0]+"\n";
 const queryPin=put("metadata/AxiomAudit.lean.template",query,true);
 check("E fresh query one import and one exact endpoint",query.split("\n").filter(x=>x.startsWith("#print axioms ")).length===1&&query.includes(C.endpoints[0]),query,null);
 const plan={
 schema:"p196-native-certified-seeded-learner-trace-first-compile-and-official-plan-preparation-v1",
 status:"INERT_42_FULL_TWO_PENDING_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PREPARATION",
 repository:C.repo,package:C.final_prefix,preparation_package:C.prefix,branch:C.branch,workflow_path:C.workflow,module:C.module,module_count:1,endpoint_count:1,endpoints:C.endpoints,
 source_sha256:source.sha256,source_git_blob:source.git_blob,source_bytes:source.bytes,compile_preparation_commit:C.source_commit,parent_source_prefix:C.source_prefix,parent_source_files:3,parent_source_inventory_sha256:load("CST:parentInventoryPin").sha256,
 accepted_dependencies:42,required_dependencies:44,pending_full_dependencies:2,pending_full_modules:inv.pending_modules,target_closure:45,physical_import_paths:88,
 protected_paths:null,prospective_compile_protection_entries:null,prospective_official_protection_entries:null,distinct_payloads:null,
 inherited_protected_paths:126,inherited_payload_locators:122,inherited_checkout_payloads:92,all_inherited_inputs_preserved:true,proposed_restoration_slots:layout.prospective_path_slots,unresolved_pin_slots:incomplete.length,
 checkout_payload_count:null,checkout_payload_bytes:null,checkout_payload_tree:null,checkout_maximum_payload_bytes:null,checkout_payload_http_calls:0,checkout_network_fallback:false,
 source_api_review_pending:false,source_api_review_commit:C.peer_API,source_api_review_sha256:load("CST:pin:peer_API").sha256,source_preparation_review_sha256:load("CST:pin:peer_API").sha256,source_Root_API_review_sha256:load("CST:pin:Root_API").sha256,source_API_Root_review:{commit:C.root_API,...load("CST:pin:Root_API")},separate_Root_source_API_adoption_claimed:true,current_source_review_count:2,
 required_review_status:C.required_ops_status,required_compile_status:C.required_compile_status,required_decoder_status:C.required_decoder_status,
 dispatch_schema:"p196-native-certified-seeded-learner-trace-first-compile-official-dispatch-v1",dispatch_mode:"FIRST_NEW_TARGET_COMPILE_THEN_SAME_OBJECT_KERNEL_AND_FRESH_AXIOM_AUDIT",
 hosted_target_compile_limit:1,planned_new_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,planned_fresh_endpoint_count:1,
 first_timeout_seconds:60,official_timeout_per_step:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,
 compiler_command:["python3","-B",C.runtime+"/harness/compile_new_module.py",C.module,"--group",C.name,"--seconds","60","--stack-kib","262144"],
 runtime:oldPlan.runtime,artifact_count:oldPlan.artifact_count,artifact_retention_days:oldPlan.artifact_retention_days,bootstrap_helpers:oldPlan.bootstrap_helpers,
 restorer_sha256:null,installer_sha256:null,requirements_sha256:null,harness_sha256:null,execution_inputs_sha256:null,workflow_sha256:null,dependency_guard_sha256:null,compile_contract_sha256:null,endpoint_plan_sha256:load("CST:endpointPin").sha256,inventory_sha256:null,accepted_import_receipt_sha256:null,checkout_payload_index_sha256:null,checkout_transport_contract_sha256:null,restoration_additions_sha256:null,official_wrapper_sha256:null,official_helper_sha256:load("CST:pin:donor/official/replay_owned_module.py").sha256,stdout_producer_sha256:load("CST:newPins")["templates/print_retained_diagnostics.py"].sha256,owned_decoder_source_sha256:load("CST:newPins")["templates/owned_decoder/decode_owned_original.js"].sha256,owned_decoder_contract_sha256:null,
 target_axiom_print_commands:0,target_source_modified_for_audit:false,compiler_log_axiom_prints_required:false,fresh_imported_audit_query:query,separate_kernel_and_axiom_receipts_required:true,independent_actual_acceptance_required:true,
 native_cache_trace_full_acceptance_sha256:oldPlan.native_cache_trace_full_acceptance_sha256,native_finite_label_full_acceptance_sha256:oldPlan.native_finite_label_full_acceptance_sha256,native_sample_unit_full_acceptance_sha256:oldPlan.native_sample_unit_full_acceptance_sha256,
 donor_operations:{commit:D.commit,prefix:D.prefix,owned_tree:D.owned_tree,manifest:load("CST:pin:donor/source_manifest.json"),original_imports:39,original_paths:126,original_payloads:122,original_checkout_payloads:92,prior_checks_retained_without_replay:true},
 source_freeze_dependency_inventory:{accepted:42,pending:2,required:44,closure:45,raw_source_review_preserved:true},
 direct_full_acceptance_pending:true,source_only:true,execution_authorized:false,activation_owner:"Root",
 actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_attempt:null,actual_log:null,actual_archive:null,actual_object:null,actual_compile_receipt:null,actual_kernel_receipt:null,actual_imported_axiom_receipt:null,actual_full_acceptance:null,
 independent_hosted_review:null,independent_decoder_review:null,actual_predecode_binding:null,
 compiler_calls:0,official_replays:0,fresh_imported_axiom_audits:0,original_log_requests:0,decoder_invocations:0,artifact_reads:0,old_import_compiles:0,old_proof_replays:0,
 full_kernel_acceptance:false,whole_native_cnf_equivalence_claimed:false,native_enablement:false,P196:"UNRESOLVED",
 template_program_pins:Object.fromEntries(Object.entries(load("CST:newPins")).filter(([p])=>p.startsWith("templates/")).map(([p,x])=>[p,x])),
 current_snapshot_and_parent_copy_distinct:{protected_source:prefix+"/reviewed_input/"+C.name+".lean.txt",parent_copy:prefix+"/prepared_source/"+C.name+".lean.txt"}
 };
 for(const d of load("CST:dependencyBindings"))plan[d.plan_sha_field]=d.sha256;
 const planPin=put("metadata/inert_plan.json",plan);store("CST:inertPlan",plan);store("CST:inertPlanPin",planPin);
 const co=load("CST:new:templates/run_first_compile.py"),bs=co.indexOf("    bindings = {"),be=co.indexOf("\n    for key, value in bindings.items():",bs),span=co.slice(bs,be);
 const dispatchRows=[...span.matchAll(/^\s*'([^']+)': (.*),$/gm)].map(m=>({field:m[1],source_expression:m[2],current_value:m[1]==="plan_sha256"||m[1]==="coordinator_sha256"||m[1]==="source_manifest_sha256"?null:plan[m[1]]??null}));
 check("E dispatch extraction has exact 32 unique fields",dispatchRows.length===32&&new Set(dispatchRows.map(x=>x.field)).size===32,{count:dispatchRows.length},32);
 put("metadata/prospective_dispatch_fields.json",{schema:"p196-certified-source-derived-prospective-dispatch-fields-v1",status:"INERT_NO_DISPATCH_OR_ACTUAL_SOURCE",source:load("CST:newPins")["templates/run_first_compile.py"],source_span:span,source_span_pin:H.pinText(span),fields:dispatchRows,unbound_fields:dispatchRows.filter(x=>x.current_value===null).map(x=>x.field),actual_dispatch:null,activation_allowed:false});
 const intake=clone(json("donor/original_intake_contract.json"));intake.schema="p196-native-certified-seeded-learner-trace-first-compile-official-original-intake-v1";intake.status="INERT_SOURCE_PREPARATION_ALL_ACTUAL_BINDINGS_UNBOUND";intake.decoder={...load("CST:newPins")["templates/owned_decoder/decode_owned_original.js"],path:"owned_decoder/decode_owned_original.js",function:"decodeNativeCertifiedSeededLearnerTraceOwnedCompileAndOfficialDiagnostics"};intake.producer={...load("CST:newPins")["templates/print_retained_diagnostics.py"],path:"print_retained_diagnostics.py"};intake.protocol="p196-native-certified-seeded-learner-trace-owned-original-compile-official-stdout-v1";intake.postcustody_metadata_boundary={whole_original_hash_before_JSON:true,key_order_independent:true,maximum_metadata_headers:2,maximum_metadata_UTF8_bytes:16384,payload_chunks_forbidden:true,proof_outcome_inference_forbidden:true,observer_source:null,actual_binding_peer:null};intake.future_execution_pending=["Seeded genuine FULL","Mixed genuine FULL","final exact operations packet","independent operations and decoder source review","Root adoption","actual tuple and postcustody bindings"];
 const intakePin=put("templates/original_intake_contract.json",intake);
 const donorManifest=json("donor/source_manifest.json"),aliases={};
 function alias(path,pin,origin){need(pin&&pin.git_blob&&pin.sha256&&Number.isInteger(pin.bytes),"Exact alias descriptor "+path);need(!aliases[path],"Unique alias path");aliases[path]={path,mode:"100644",bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob,origin};}
 for(const row of donorManifest.files)alias("reference/accepted_sample_facts_operations/"+row.path,row,{commit:D.commit,path:D.prefix+"/"+row.path,kind:"EXISTING_IMMUTABLE_GIT_BLOB"});
 for(const p of ["source_manifest.json","review_request.json","owned_decoder/review_request.json"])alias("reference/accepted_sample_facts_operations/"+p,load("CST:pin:donor/"+p),{commit:D.commit,path:D.prefix+"/"+p,kind:"EXISTING_IMMUTABLE_GIT_BLOB"});
 const refs=[
 ["source/"+C.name+".lean.txt","source"],["reference/current_source_API_review.json","peer_API"],["reference/current_source_Root_API_review.json","Root_API"],["reference/current_source_API_request.json","source_request"],["reference/current_import_projection.json","current_import_projection"],
 ["reference/native_finite_trace_label_full_acceptance.json","NativeFiniteTraceLabelAgreement_FULL"],["reference/native_seed_constructor_full_acceptance.json","Seed196Constructor_FULL"],["reference/native_sample_facts_full_acceptance.json","facts_FULL"],
 ["reference/current_mixed_source_API.json","mixed_Root_API"],["reference/current_mixed_source.lean","mixed_source"],["reference/current_mixed_prospective_inventory.json","mixed_inventory"],["reference/current_mixed_stage_E_source.js","mixed_stage_E_source"],["reference/current_seeded_source.lean","seeded_source"],["reference/current_sample_facts_source.lean","facts_source"],
 ["reference/accepted_sample_facts_current_operations_review.json","donor_activation/independent_hosted_review.json"],["reference/accepted_sample_facts_actual_dispatch.json","donor_activation/dispatch.json"],
 ["history/accepted_sample_facts_prior_blocked_consumer_review.json","donor_original_consumer_review"],["source/bounded_default_source_queries.json","source_checkpoint_queries"],["source/source_checkpoint.json","source_checkpoint_record"]
 ];
 for(const [path,key]of refs)alias(path,load("CST:pin:"+key),load("CST:origin:"+key)||{immutable_blob:load("CST:pin:"+key).git_blob,kind:"EXACT_RETAINED_PUBLISHED_BLOB"});
 store("CST:aliases",aliases);
 put("metadata/immutable_input_references.json",{schema:"p196-certified-retained-source-input-reference-v1",inputs:refs.map(([path,key])=>({path,key,...load("CST:pin:"+key),origin:load("CST:origin:"+key)??null})),donor_alias_count:900,all_donor_paths_preserved:true,read_source_only:true,old_validators_invoked:0});
 put("history/initial_peer_locator_parse.json",load("CST:history:initial_peer_locator_parse"));
 put("history/donor_adoption_name_observation.json",load("CST:history:donor_adoption_name_observation"));
 return {plan:planPin,layout:layoutPin,query:queryPin,intake:intakePin,aliases:Object.keys(aliases).length,prospective_path_slots:layout.prospective_path_slots,unresolved_pin_slots:incomplete.length,dispatch_fields:dispatchRows.length,new_records:load("CST:newChecks").length};
}
return constructCertifiedStageE;
