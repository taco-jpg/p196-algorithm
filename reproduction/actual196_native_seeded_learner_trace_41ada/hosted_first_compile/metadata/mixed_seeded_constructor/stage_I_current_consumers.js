function bindMixedCurrentConsumers(S,D,H,helpersSource) {
 const U=eval("("+helpersSource+")")(S,D,H),C=S.constants,read=p=>U.raw(p),clean=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 U.need(!S.completed_stages.includes("I_CURRENT_CONSUMER_BINDINGS_AND_COVERAGE"),"Current consumer binding must be new");
 const plan=S.current_plan,programPaths=["run_first_compile.py","official/run_same_object.py","require_actual_dependencies.py"];
 const planFields=[...new Set(programPaths.flatMap(p=>[...read(p).matchAll(/plan\[['"]([^'"]+)['"]\]/g)].map(m=>m[1])))].sort();
 const planCoverage=planFields.map(field=>({field,present:Object.prototype.hasOwnProperty.call(plan,field),resolved:plan[field]!==null&&plan[field]!==undefined,value:plan[field]}));
 U.check("new_final_current_plan_all_consumed_fields_resolved",planCoverage.every(r=>r.present&&r.resolved),
   {current_plan:S.plan_pin,field_count:planCoverage.length,unresolved:planCoverage.filter(r=>!r.present||!r.resolved)});
 const co=read("run_first_compile.py"),bindingText=co.split("    bindings = {\n")[1]?.split("\n    }\n    for key, value in bindings.items():")[0];
 U.need(!!bindingText,"Exact coordinator binding table");
 const bindings={};
 for(const line of bindingText.split("\n")){
   const m=line.match(/^\s*'([^']+)': (.+),$/);U.need(!!m,"Exact current digest binding line");
   const [unused,key,expr]=m;
   if(expr==="PLAN_SHA")bindings[key]=S.plan_pin.sha256;
   else if(expr==="digest(Path(__file__))")bindings[key]=S.coordinator_pin.sha256;
   else if(expr==="digest(package / 'source_manifest.json')")bindings[key]=null;
   else{const f=expr.match(/^plan\['([^']+)'\]$/);U.need(!!f&&typeof plan[f[1]]==="string"&&/^[0-9a-f]{64}$/.test(plan[f[1]]),"Current plan digest");bindings[key]=plan[f[1]];}
 }
 U.check("new_current_27_dispatch_digest_fields",Object.keys(bindings).length===27&&Object.values(bindings).filter(v=>v===null).length===1&&
   bindings.source_manifest_sha256===null&&bindings.seeded_full_acceptance_sha256===S.seeded_FULL.sha256&&
   bindings.sample_unit_full_acceptance_sha256===S.available_direct_FULL.sha256,
   {bindings,self_hash_exclusion:"The final manifest digest is supplied and checked at Root candidate construction.",actual_dispatch:null});
 S.dispatch_bindings=bindings;
 const oldDispatch=JSON.parse(D.bodies[D.mapping["activation_dispatch_contract.json"].git_blob]);
 const dispatch={...oldDispatch,schema:"p196-native-seeded-learner-trace-dispatch-source-contract-v1",
   repository:C.repository,branch:C.branch,workflow:C.workflow,package:C.prefix,required_schema:plan.dispatch_schema,
   digest_key_count:Object.keys(bindings).length,digest_bindings:bindings,current_source_repair:"MIXED_THREE_QUALIFIED_CLOSED_BINDERS",
   expected_parent:null,independent_review_sha256:null,actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_attempt:null};
 dispatch.independent_review_consumers=oldDispatch.independent_review_consumers.map(k=>k==="constructor_full_acceptance_sha256"?"seeded_full_acceptance_sha256":k==="finite_trace_full_acceptance_sha256"?"sample_unit_full_acceptance_sha256":k);
 S.dispatch_contract_pin=U.json("activation_dispatch_contract.json",dispatch);
 const directPins={
   restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",requirements_sha256:"requirements.json",
   harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",
   workflow_sha256:"workflow.yml.draft",dependency_guard_sha256:"require_actual_dependencies.py",
   compile_contract_sha256:"compile_source/first_compile_contract.json",source_api_review_sha256:"compile_source/independent_source_API_review.json",
   endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",inventory_sha256:"compile_source/harness/import_inventory.json",
   accepted_import_receipt_sha256:"accepted_imports.json",checkout_payload_index_sha256:"checkout_payload_index.json",
   checkout_transport_contract_sha256:"checkout_transport_contract.json",seeded_full_acceptance_sha256:S.seeded_FULL.path,
   sample_unit_full_acceptance_sha256:S.available_direct_FULL.path,restoration_additions_sha256:"restoration_additions.json",
   source_Root_API_adoption_sha256:"reference/current_source_Root_API_adoption.json",dependency_union_sha256:"metadata/mixed_seeded_prospective_import_inventory.json",
   official_wrapper_sha256:"official/run_same_object.py",official_helper_sha256:"official/replay_owned_module.py",
   stdout_producer_sha256:"print_retained_diagnostics.py",owned_decoder_source_sha256:"owned_decoder/decode_owned_original.js",
   owned_decoder_contract_sha256:"owned_decoder/binding_contract.json"
 };
 const digestRows=Object.entries(directPins).map(([field,path])=>({field,path,pin:S.mapping[path],pass:S.mapping[path]?.sha256===bindings[field]}));
 U.check("new_current_dispatch_digests_match_exact_current_paths",digestRows.every(r=>r.pass),
   {rows:digestRows,manifest_digest_runtime_bound:true,coordinator:S.coordinator_pin,plan:S.plan_pin});
 const sourceInputs=plan.compile_source_files.map(r=>({path:"compile_source/"+r.path,pin:S.mapping["compile_source/"+r.path],planned:r,
   pass:S.mapping["compile_source/"+r.path]?.sha256===r.sha256&&S.mapping["compile_source/"+r.path]?.bytes===r.bytes}));
 U.check("new_current_seven_compile_inputs_bound",sourceInputs.length===7&&sourceInputs.every(r=>r.pass),
   {inputs:sourceInputs,source_unchanged:S.source_pin,source_API:S.api_pin});
 const programs=["run_first_compile.py","restore_inputs.py","official/run_same_object.py","require_actual_dependencies.py"];
 const rows=[],add=(consumer,path,kind="LITERAL_PACKAGE_PATH")=>{
   if(rows.some(r=>r.consumer===consumer&&r.path===path&&r.kind===kind))return;
   let binding,status;
   if(path==="source_manifest.json"){status="RUNTIME_BOUND_EXCLUDED_SELF_HASH";binding=null;}
   else if(["dispatch.json","independent_hosted_review.json"].includes(path)){status="ROOT_ACTIVATION_ADDITION_PENDING";binding=null;}
   else if(["compile_source","checkout_payloads"].includes(path)){status="CURRENT_PACKAGE_DIRECTORY";binding=null;}
   else if(path==="execution_evidence"){status="FUTURE_RUNTIME_OUTPUT_DIRECTORY";binding=null;}
   else{status="CURRENT_PACKAGE_FILE";binding=S.mapping[path]||null;}
   rows.push({consumer,path,kind,status,identity:binding?clean(binding):null});
 };
 for(const p of programs){
   const t=read(p);
   for(const m of t.matchAll(/(?:package|self\.package)\s*\/\s*(['"])([^'"]+)\1|(?:read|load)\(package,\s*(['"])([^'"]+)\3/g))add(p,m[2]||m[4]);
 }
 const guard=read("require_actual_dependencies.py"),donorLiteral=guard.split("\n").find(l=>l.startsWith("DONOR = "));
 U.need(!!donorLiteral,"Exact retained donor descriptor declaration");
 const donorDescriptors=JSON.parse(donorLiteral.slice("DONOR = ".length));
 for(const d of Object.values(donorDescriptors))add("require_actual_dependencies.py",d.path,"PINNED_DONOR_METADATA");
 for(const d of S.direct_FULLs)add("require_actual_dependencies.py",d.path,"PINNED_CURRENT_GENUINE_FULL");
 for(const p of ["compile_source/independent_source_API_review.json","reference/current_source_Root_API_adoption.json","metadata/mixed_seeded_prospective_import_inventory.json"])
   add("require_actual_dependencies.py",p,"PINNED_CURRENT_OR_EXPLICIT_HISTORICAL_METADATA");
 for(const row of sourceInputs)add("run_first_compile.py",row.path,"DYNAMIC_SEVEN_COMPILE_INPUTS");
 for(const e of JSON.parse(read("checkout_payload_index.json")).entries)add("restore_inputs.py","checkout_payloads/"+e.sha256,"DYNAMIC_IMMUTABLE_PAYLOAD");
 const parent=JSON.parse(read("history/parent_source_inventory.json"));
 const external=parent.files.map(r=>({consumer:"run_first_compile.py",path:C.source_prefix+"/"+r.path,kind:"EXTERNAL_CANONICAL_CURRENT_SOURCE",identity:clean(r)}));
 U.check("new_current_literal_and_dynamic_consumer_paths_covered",rows.every(r=>r.status!=="CURRENT_PACKAGE_FILE"||r.identity!==null)&&
   external.length===8&&parent.commit===C.source_commit&&parent.prefix===C.source_prefix,
   {package_consumer_rows:rows.length,canonical_parent_paths:external.length,
    missing:rows.filter(r=>r.status==="CURRENT_PACKAGE_FILE"&&!r.identity),self_hash_refs:rows.filter(r=>r.status==="RUNTIME_BOUND_EXCLUDED_SELF_HASH").length});
 S.canonical_source_mapping=Object.fromEntries(parent.files.map(r=>[r.path,{...r}]));
 S.consumer_path_coverage_pin=U.json("metadata/mixed_seeded_current_consumer_path_coverage.json",{
   schema:"p196-current-mixed-consumer-path-coverage-v1",rows,external_parent_paths:external,
   all_current_file_identities_present:true,self_hash_policy:"Manifest references have null identity and are supplied by the independent current review/Root dispatch. They never retain donor manifest hashes.",
   future_activation_additions:["dispatch.json","independent_hosted_review.json",C.workflow],source_only:true,subject_programs_evaluated:0});
 S.plan_consumer_fields_pin=U.json("metadata/mixed_seeded_current_plan_consumer_fields.json",{
   schema:"p196-current-mixed-plan-consumer-fields-v1",plan:S.plan_pin,programs:programPaths.map(p=>S.mapping[p]),fields:planCoverage,
   dispatch_bindings:bindings,path_bindings:digestRows,all_fields_resolved:true,subject_programs_evaluated:0});
 const inventory=JSON.parse(read("compile_source/harness/import_inventory.json")),byName=new Map(inventory.modules.map(r=>[r.module,r]));
 const seen=new Set(),todo=[...inventory.direct_p196_imports];
 while(todo.length){const n=todo.pop();if(seen.has(n))continue;U.need(byName.has(n),"Reachable new import exists");seen.add(n);todo.push(...byName.get(n).direct_p196_imports);}
 U.check("new_current_Mixed_exact_reachable_42_module_union",seen.size===42&&inventory.modules.every(r=>seen.has(r.module))&&!seen.has(C.module),
   {direct:inventory.direct_p196_imports,reachable_imports:seen.size,target_closure:seen.size+1,inherited_source_semantics_replayed:0});
 const compileContract=JSON.parse(read("compile_source/first_compile_contract.json"));
 const decoderContract=JSON.parse(read("owned_decoder/binding_contract.json")),stdout=JSON.parse(read("stdout_export_contract.json"));
 U.check("new_current_compile_and_diagnostic_metadata_scope",
   compileContract.status==="FROZEN_REVIEWED_SEEDED_LEARNER_TRACE_SOURCE_ALL_IMPORTS_FULL"&&compileContract.source_boundary_commit===C.source_commit&&
   compileContract.source_review_status===S.source_API.status&&compileContract.required_dependencies===42&&compileContract.endpoint_count===3&&
   compileContract.compiler_timeout_seconds===60&&compileContract.address_space_limit_bytes===8589934592&&compileContract.lean_threads===1&&compileContract.stack_kib===262144&&compileContract.warning_as_error===true&&
   decoderContract.scope.accepted_dependencies===42&&decoderContract.scope.endpoint_count===3&&decoderContract.role_count===37&&
   decoderContract.decoder.sha256===S.mapping["owned_decoder/decode_owned_original.js"].sha256&&decoderContract.producer.sha256===S.mapping["print_retained_diagnostics.py"].sha256&&
   stdout.role_count===37&&stdout.source_stages.endpoint_count===3&&JSON.stringify(decoderContract.roles.map(r=>r.role))===JSON.stringify(stdout.roles.map(r=>r.role)),
   {compile_contract:S.compile_contract_pin,decoder_contract:S.decoder_contract_pin,stdout_contract:S.stdout_contract_pin,
    subject_calls:0,decoder_calls:0,fixture_calls:0});
 S.required_review_fields={...JSON.parse(D.bodies[D.mapping["review_request.json"].git_blob]).required_review_fields,
   status:C.required_ops_status,compile_status:C.required_compile_status,decoder_status:C.required_decoder_status,module:C.module,
   module_count:1,endpoint_count:3,endpoints:U.clone(S.endpoints),accepted_dependencies:42,required_dependencies:42,target_closure:43,physical_import_paths:84,
   protected_paths:S.counts.protected_paths,distinct_payloads:S.counts.distinct_payloads,prospective_compile_protection_entries:S.counts.compile_protections,
   prospective_official_protection_entries:S.counts.official_protections,checkout_payload_count:S.counts.checkout_payloads,checkout_payload_bytes:S.counts.checkout_bytes,
   checkout_maximum_payload_bytes:S.counts.checkout_maximum,source_sha256:S.source_pin.sha256,source_bytes:S.source_pin.bytes,source_git_blob:S.source_pin.git_blob,
   source_api_review_commit:C.source_API_commit,source_api_review_sha256:S.api_pin.sha256,planned_fresh_endpoint_count:3,...bindings};
 delete S.required_review_fields.constructor_full_acceptance_sha256;delete S.required_review_fields.finite_trace_full_acceptance_sha256;
 for(const p of ["source_manifest.json","review_request.json","owned_decoder/review_request.json"])
   U.alias("history/frozen_seeded_repair1_operations/"+p,D.mapping[p]);
 U.json("metadata/mixed_seeded_constructor/program_derivation_inventory.json",{
   schema:"p196-current-mixed-exact-source-derivation-inventory-v1",donor:{commit:C.donor_commit,tree:C.donor_tree,prefix:C.donor_prefix},
   derivations:S.derivations,recovery_derivations:S.recovery_new_materialization_records,
   adopted_old_comparisons_replayed:0,old_lost_receipts_reconstructed:false,source_text_only:true,subject_calls:0});
 U.json("metadata/mixed_seeded_constructor/current_source_API_consumer_scope.json",{
   schema:"p196-current-mixed-source-API-scope-v1",source:S.source_pin,current_source_API:{commit:C.source_API_commit,...clean(S.api_pin)},
   current_Root_API:{commit:C.Root_API_commit,...clean(S.Root_API_pin)},historical_schema:S.review_schema_pin,
   historical_source_freeze:{genuine_FULL_imports:40,pending_FULL_imports:["NativeSeededEdgeTrace","NativeSampleUnitContinuation"]},
   current_FULL_imports:42,current_pending_FULL_imports:0,current_direct_FULL:S.direct_FULLs.map(d=>({module:d.module,commit:d.commit,...clean(d)})),
   source_semantic_checks_replayed:0,source_program_evaluation_calls:0});
 U.put("README.md",[
   "# NativeSeededLearnerTrace — first compile and same-object verification source",
   "",
   "This immutable source packet retains the exact 9,239-byte three-Closed-binder Lean source and its accepted source/API review.",
   "All 42 imported modules have genuine FULL acceptance. The new target remains uncompiled and has no actual object or run tuple.",
   "",
   "The configured later Root-owned execution compiles this target once with 60 seconds, 8 GiB, one Lean thread, a 262144 KiB stack and fatal warnings, then checks that same object and performs one fresh imported audit of the three ordered endpoints.",
   "Restoration uses 135 exact prior/input paths, 131 unique contents and 101 immutable checkout payloads totalling 11,984,167 bytes. The target compile protects 136 paths; the separate kernel/audit scope protects 158.",
   "",
   "The Seeded dependency's original compile run ended with a later wrapper failure after successful compilation. Its separate successful same-object official run is bound explicitly in its genuine Root FULL record. Neither original is reopened.",
   "",
   "All source operations, decoder and actual-input reviews remain separately required. This packet grants no activation, execution or proof acceptance. The two activation files and workflow placement belong to Root.",
   "All donor paths, overwritten source bodies, failed-source histories and earlier inert checkpoints are preserved. P196 remains unresolved.",
   ""
 ].join("\n"));
 U.json("metadata/mixed_seeded_constructor/construction_contract.json",{
   schema:"p196-current-mixed-source-construction-contract-v1",source_only:true,source:C.source_commit,source_pin:S.source_pin,
   operation_donor:{commit:C.donor_commit,tree:C.donor_tree,prefix:C.donor_prefix},current_direct_FULL:S.direct_FULLs.map(d=>({module:d.module,commit:d.commit,...clean(d)})),
   current_counts:S.counts,programs_not_evaluated:true,compiler_calls:0,proof_calls:0,source_validator_calls:0,old_validator_calls:0,
   original_calls:0,decoder_calls:0,fixture_calls:0,ref_mutations:0,workflow_calls:0,execution_authorized:false,
   missing_stage_G_draft_reconstructed:false,source_semantics_replayed:0,
   exact_current_source_scope:"Exact accepted source/API predicates and proof bodies remain unchanged. No actual certificate or original-196 DFA is instantiated; residual premises are reviewed separately after this packet is consumable.",
   actual_compile:null,actual_object:null,actual_kernel:null,actual_axiom_audit:null,full_kernel_acceptance:false,P196:"UNRESOLVED"});
 S.completed_stages.push("I_CURRENT_CONSUMER_BINDINGS_AND_COVERAGE");
 return S;
}