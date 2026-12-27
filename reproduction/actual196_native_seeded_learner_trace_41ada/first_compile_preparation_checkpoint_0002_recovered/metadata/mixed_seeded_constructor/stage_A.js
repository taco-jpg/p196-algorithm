function(F,I,H,make,acceptedSampleUnitRow,endpointStatements) {
 const clone=x=>JSON.parse(JSON.stringify(x));
 const C={repository:"taco-jpg/p196-algorithm",root:"/workspace/scratch/41adaf5a294f",
  donor_commit:F.commit,donor_tree:F.tree,donor_prefix:F.prefix,
  source_commit:I.source_context.commit,source_tree:I.source_context.tree,source_prefix:I.source_context.prefix,
  source_API_commit:I.source_API_commit,Root_API_commit:I.Root_API_commit,Root_API_tree:I.Root_API_tree,
  prefix:"reproduction/actual196_native_seeded_learner_trace_41ada/hosted_first_compile",
  runtime:"native_seeded_learner_trace/first_compile",staging:"/tmp/p196_native_seeded_learner_trace_first_compile_staging",
  branch:"research/41ada-native-seeded-learner-trace-first-compile",
  workflow:".github/workflows/research-41ada-native-seeded-learner-trace-first-compile.yml",
  module:"P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededLearnerTrace",
  namespace:"Agent104.DFASafety.NativeCNF.NativeSeededLearnerTrace",short:"NativeSeededLearnerTrace",
  required_ops_status:"PASS_NATIVE_SEEDED_LEARNER_TRACE_HOSTED_FIRST_COMPILE_AND_OFFICIAL_PACKET",
  required_compile_status:"PASS_NATIVE_SEEDED_LEARNER_TRACE_FIRST_COMPILE_SOURCE",
  required_decoder_status:"PASS_NATIVE_SEEDED_LEARNER_TRACE_OWNED_COMPILE_AND_OFFICIAL_STDOUT_DECODER_SOURCE"};
 const S={schema:"p196-mixed-seeded-source-operations-constructor-state-v1",constants:C,mapping:clone(F.mapping),baseline_mapping:clone(F.mapping),
  bodies:clone(F.bodies),known_git_blobs:[...new Set(Object.values(F.mapping).map(x=>x.git_blob))],
  changes:[],derivations:[],checks:[],failures:[],resolved_failures:[],completed_stages:[],constructor_data_invocations:1,
  source_only:true,preparation_complete:false,execution_authorized:false,compiler_calls:0,proof_calls:0,original_calls:0,
  decoder_invocations:0,old_validator_invocations:0,old_checks_replayed:0,activation_calls:0,ref_mutations:0,P196:"UNRESOLVED"};
 const {need,check,alias,json}=make(S,F,H),clean=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const source=I.files.source,api=JSON.parse(I.files.source_API.raw),root=JSON.parse(I.files.Root_API.raw),request=JSON.parse(I.files["review_request.json"].raw);
 const imports=source.raw.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim());
 check("new_mixed_source_API_and_Root_operation_inputs_bound",
  source.pin.git_blob===I.source_context.source_pin.git_blob&&api.reviewed_commit===C.source_commit&&api.reviewed_tree===C.source_tree&&
  api.module===C.module&&api.source_git_blob===source.pin.git_blob&&api.source_sha256===source.pin.sha256&&api.source_bytes===source.pin.bytes&&
  root.source_commit===C.source_commit&&root.source_tree===C.source_tree&&root.module===C.module&&
  JSON.stringify(root.source)===JSON.stringify(clean(source.pin))&&root.independent_review_commit===C.source_API_commit&&
  JSON.stringify(root.independent_review)===JSON.stringify(clean(I.files.source_API.pin))&&
  I.Root_API_commit_metadata.sha===C.Root_API_commit&&I.Root_API_commit_metadata.tree.sha===C.Root_API_tree,
  {source:clean(source.pin),peer:clean(I.files.source_API.pin),Root:clean(I.files.Root_API.pin),prior_44_222_and_Root_31_checks_replayed:0});
 need(Object.keys(request.required_fields).length===24,"Exact current narrow source request");
 S.module=C.module;S.source_request=request;S.source_API=api;S.Root_API=root;S.direct=imports;S.endpoints=clone(api.endpoints);
 S.inherited_modules=clone(F.inventory.modules);S.donor_counts=clone(F.counts);
 for(const [name,value] of Object.entries(I.files)){
  if(typeof value.raw!=="string")continue;
  S.bodies[value.pin.git_blob]=value.raw;S.known_git_blobs.push(value.pin.git_blob);
  alias("reference/current_mixed_inputs/"+name.replaceAll("/","__"),value.pin);
 }
 S.source_pin=alias("compile_source/NativeSeededLearnerTrace.lean.txt",source.pin);
 S.api_pin=alias("compile_source/independent_source_API_review.json",I.files.source_API.pin);
 S.Root_API_pin=alias("reference/current_source_Root_API_adoption.json",I.files.Root_API.pin);
 const sourceRows=I.source_directory.map(row=>{
  need(row.type==="file","Current source preparation is the exact flat eight-file packet");
  const path=row.name,key=path==="NativeSeededLearnerTrace.lean.txt"?"source":path,pin=I.files[key].pin;
  need(row.sha===pin.git_blob&&row.size===pin.bytes,"Exact saved source publication body: "+path);
  alias("history/current_mixed_source/"+path,pin);return {path,mode:"100644",...clean(pin)};
 }).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 check("new_eight_file_parent_source_copy_binding",sourceRows.length===8&&new Set(sourceRows.map(x=>x.path)).size===8,
  {commit:C.source_commit,files:sourceRows,source_compiler_calls:0});
 S.parent_inventory_pin=json("history/parent_source_inventory.json",{schema:"p196-mixed-seeded-parent-source-inventory-v1",
  source_commit:C.source_commit,source_tree:C.source_tree,source_prefix:C.source_prefix,files:sourceRows,source_only:true});
 const endpoint={schema:"p196-native-seeded-learner-trace-endpoint-plan-v1",status:"UNCOMPILED_SOURCE_ONLY",
  module:C.module,namespace:C.namespace,endpoint_count:3,
  endpoints:endpointStatements.map(row=>({name:row.name.split(".").pop(),qualified_name:row.name,full_statement:row.statement,compiled:false,official_audited:false})),
  expected_axioms_policy:["propext","Classical.choice","Quot.sound"],actual_axioms:null,actual_object:null,actual_compile_receipt:null,actual_official_receipt:null,
  source:clean(S.source_pin),execution_authorized:false};
 check("new_three_endpoint_operation_plan_bound",endpoint.endpoints.length===3&&endpoint.endpoints.every((e,i)=>e.qualified_name===S.endpoints[i])&&
  endpoint.endpoints.every(e=>source.raw.includes(e.full_statement)),
  {ordered_endpoints:S.endpoints,prior_endpoint_semantics_replayed:0});
 S.endpoint_pin=json("compile_source/harness/endpoint_plan.json",endpoint);
 S.snapshot_destination=C.root+"/"+C.runtime+"/reviewed_input/NativeSeededLearnerTrace.lean.txt";
 const names={plan:"plan.json",inventory:"compile_source/harness/import_inventory.json",requirements:"requirements.json",checkout_index:"checkout_payload_index.json",source_manifest:"source_manifest.json"};
 S.donor_descriptors={};
 for(const [name,path]of Object.entries(names))S.donor_descriptors[name]=alias("reference/frozen_seeded_repair1_operations_metadata/"+name+".json",F.mapping[path]);
 const full=JSON.parse(I.SampleUnit_FULL.raw),sampleRow=clone(acceptedSampleUnitRow),seeded=I.current_Seeded_source;
 check("new_genuine_SampleUnit_row_added_without_pending_Seeded_promotion",
  S.inherited_modules.length===40&&!S.inherited_modules.some(r=>r.module===sampleRow.module||r.module===imports[0])&&
  imports.length===2&&imports[0]==="P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededEdgeTrace"&&imports[1]===sampleRow.module&&
  sampleRow.full_acceptance_commit===I.SampleUnit_FULL.commit&&full.full_kernel_acceptance===true&&full.root_full_acceptance===true&&
  sampleRow.source_git_blob===full.source.git_blob&&sampleRow.object_git_blob===full.object.git_blob&&I.Seeded_FULL===null&&I.Seeded_object===null,
  {inherited_pairs:40,current_genuine_imports:41,pending_imports:1,prospective_imports:42,closure:43,SampleUnit_FULL_commit:I.SampleUnit_FULL.commit,Seeded_FULL:null});
 S.modules=S.inherited_modules.concat([sampleRow]).sort((a,b)=>a.module<b.module?-1:a.module>b.module?1:0);
 S.pending_module={module:imports[0],source_commit:seeded.source_commit,source:clean(seeded.pin),
  direct_p196_imports:seeded.raw.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim()),
  source_API_commit:I.current_Seeded_API.commit,Root_source_API_commit:I.current_Seeded_Root_API.commit,
  actual_object:null,actual_FULL:null,status:"SOURCE_API_ACCEPTED_GENUINE_FULL_PENDING"};
 S.pending_full=clone(S.pending_module);
 const fullPin=clean(I.SampleUnit_FULL.pin);S.bodies[fullPin.git_blob]=I.SampleUnit_FULL.raw;S.known_git_blobs.push(fullPin.git_blob,sampleRow.object_git_blob,sampleRow.source_git_blob);
 const fullAlias=alias("reference/native_sample_unit_full_acceptance.json",fullPin);
 alias("reference/imports/NativeSampleUnitContinuation.lean",{bytes:sampleRow.source_bytes,sha256:sampleRow.source_sha256,git_blob:sampleRow.source_git_blob});
 alias("reference/imports/NativeSampleUnitContinuation.olean",{bytes:sampleRow.object_bytes,sha256:sampleRow.object_sha256,git_blob:sampleRow.object_git_blob});
 alias("reference/pending_Seeded_source.lean",seeded.pin);S.bodies[seeded.pin.git_blob]=seeded.raw;S.known_git_blobs.push(seeded.pin.git_blob);
 S.available_direct_FULL={path:fullAlias.path,module:sampleRow.module,commit:I.SampleUnit_FULL.commit,...fullPin,genuine_full:true,
  module_identity:{source_sha256:sampleRow.source_sha256,source_bytes:sampleRow.source_bytes,source_git_blob:sampleRow.source_git_blob,
   object_sha256:sampleRow.object_sha256,object_bytes:sampleRow.object_bytes,object_git_blob:sampleRow.object_git_blob},
  direct_p196_imports:clone(sampleRow.direct_p196_imports),required_fields:Object.entries(full).map(([key,value])=>({field:[key],value:clone(value)}))};
 S.prospective_inventory_pin=json("metadata/mixed_seeded_prospective_import_inventory.json",{
  schema:"p196-mixed-seeded-current-incomplete-import-inventory-v1",status:"41_GENUINE_FULL_IMPORTS_ONE_PENDING_NO_ACTIVATION",
  module:C.module,direct_p196_imports:S.direct,inherited_imports:40,genuine_FULL_imports:41,pending_FULL_imports:1,
  prospective_imports:42,total_closure:43,modules:S.modules,pending_modules:[S.pending_module],
  inherited_inventory:{commit:F.commit,...clean(F.mapping["compile_source/harness/import_inventory.json"])},
  genuine_SampleUnit_FULL:{commit:I.SampleUnit_FULL.commit,...fullPin},source_freeze_history:{genuine_FULL_imports:40,pending_FULL_imports:["NativeSeededEdgeTrace","NativeSampleUnitContinuation"],records_unchanged:true},
  target_compiled:false,actual_target_object:null,source_only:true,execution_authorized:false});
 S.review_schema_pin=json("metadata/mixed_seeded_current_source_API_consumer_schema.json",{
  schema:"p196-mixed-seeded-current-source-API-consumer-schema-v1",source_API_commit:C.source_API_commit,source_API:S.api_pin,
  required_source_review_fields:clone(request.required_fields),Root_commit:C.Root_API_commit,Root_record:S.Root_API_pin,Root_required_fields:clone(root),
  historical_source_freeze:{accepted:40,pending:2,prospective_imports:42,target_closure:43,records_preserved:true},
  current_dependency_state:{genuine_FULL_imports:41,pending:["NativeSeededEdgeTrace"],SampleUnit_FULL:I.SampleUnit_FULL.commit,Seeded_FULL:null},
  source_review_comparisons_replayed:0,Root_review_comparisons_replayed:0,subject_calls:0});
 S.naming_pairs=[
  [F.prefix,C.prefix],["native_seeded_edge_trace/closed_namespace_repair1_compile",C.runtime],
  ["/tmp/p196_native_seeded_edge_trace_closed_namespace_repair1_compile_staging",C.staging],
  [".github/workflows/research-41ada-native-seeded-edge-trace-closed-namespace-repair1-compile.yml",C.workflow],
  ["research/41ada-native-seeded-edge-trace-closed-namespace-repair1-compile",C.branch],
  ["decodeNativeSeededEdgeTraceClosedNamespaceRepair1OwnedCompileAndOfficialDiagnostics","decodeNativeSeededLearnerTraceOwnedCompileAndOfficialDiagnostics"],
  ["p196-native-seeded-edge-trace-closed-namespace-repair1-owned-original-compile-official-stdout-v1","p196-native-seeded-learner-trace-owned-original-compile-official-stdout-v1"],
  ["NATIVE_SEEDED_EDGE_TRACE_CLOSED_NAMESPACE_REPAIR1","NATIVE_SEEDED_LEARNER_TRACE"],
  ["NativeSeededEdgeTrace","NativeSeededLearnerTrace"],["native_seeded_edge_trace","native_seeded_learner_trace"],
  ["native-seeded-edge-trace","native-seeded-learner-trace"],["NATIVE_SEEDED_EDGE_TRACE","NATIVE_SEEDED_LEARNER_TRACE"],
  ["SEEDED_EDGE_TRACE","SEEDED_LEARNER_TRACE"],["seeded-edge-trace","seeded-learner-trace"]];
 S.preparation_gate_pin=json("metadata/mixed_seeded_preparation_gate.json",{
  schema:"p196-mixed-seeded-source-preparation-gate-v1",status:"CURRENT_SOURCE_LAYOUT_AVAILABLE_SEEDED_FULL_PENDING",
  source:clean(S.source_pin),source_API:clean(S.api_pin),Root_source_API:clean(S.Root_API_pin),
  inherited_operations_commit:F.commit,inherited_paths:741,inherited_pairs:40,genuine_imports:41,pending_imports:1,prospective_imports:42,target_closure:43,
  actual_SampleUnit_FULL:I.SampleUnit_FULL.commit,actual_Seeded_FULL:null,actual_Seeded_object:null,
  prospective_compile:1,prospective_same_object_kernel:1,prospective_fresh_imported_audit:1,endpoint_count:3,
  timeout_per_stage:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,
  active_plan_finalized:false,dispatch_finalized:false,preparation_complete:false,actual_target_source_commit:null,actual_run_id:null,actual_job_id:null,actual_attempt:null,
  actual_target_object:null,actual_target_compile_receipt:null,actual_target_kernel_receipt:null,actual_target_axiom_receipt:null,
  source_only:true,execution_authorized:false,compiler_calls:0,original_calls:0,decoder_calls:0,old_validator_calls:0,ref_mutations:0,P196:"UNRESOLVED"});
 S.completed_stages.push("A_CURRENT_MIXED_SOURCE_API_LAYOUT_AND_ONE_PENDING_DIRECT_FULL");return S;
}