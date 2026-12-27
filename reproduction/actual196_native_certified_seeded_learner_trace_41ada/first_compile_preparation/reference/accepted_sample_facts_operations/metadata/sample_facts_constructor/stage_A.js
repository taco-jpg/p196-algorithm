function(F,H,make,I) {
 const clone=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const clean=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),file=k=>I.files[k],J=k=>JSON.parse(file(k).raw);
 const C={repository:"taco-jpg/p196-algorithm",root:"/workspace/scratch/41adaf5a294f",
  donor_commit:F.commit,donor_tree:F.tree,donor_prefix:F.prefix,
  source_commit:I.source_commit,source_tree:I.source_tree,source_prefix:I.source_prefix,
  source_API_commit:I.source_API_commit,Root_API_commit:I.source_API_commit,Root_API_tree:I.source_API_tree,
  prefix:"reproduction/actual196_native_sample_facts_certificate_41ada/hosted_first_compile",
  runtime:"native_sample_facts_certificate/first_compile",
  branch:"research/41ada-native-sample-facts-certificate-first-compile",
  workflow:".github/workflows/research-41ada-native-sample-facts-certificate-first-compile.yml",
  module:"P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleFactsCertificate",
  namespace:"Agent104.DFASafety.NativeCNF.NativeSampleFactsCertificate",short:"NativeSampleFactsCertificate"};
 const S={schema:"p196-sample-facts-operations-source-construction-v1",constants:C,mapping:clone(F.mapping),baseline_mapping:clone(F.mapping),
  bodies:{},known_git_blobs:Object.values(F.mapping).map(x=>x.git_blob),changes:[],derivations:[],checks:[],failures:[],
  input_pins:{},completed_stages:[],constructor_data_invocations:1,source_only:true,preparation_complete:false,
  execution_authorized:false,compiler_calls:0,proof_calls:0,original_calls:0,decoder_invocations:0,
  old_validator_invocations:0,old_checks_replayed:0,activation_calls:0,ref_mutations:0,P196:"UNRESOLVED"};
 const {alias,json,check,need}=make(S,F,H);
 for(const[k,v]of Object.entries(I.files)){S.input_pins[k]=clean(v.pin);S.bodies[v.pin.git_blob]=v.raw;S.known_git_blobs.push(v.pin.git_blob);}
 const A=J("source_API"),Q=J("review_request.json"),M=J("source_manifest.json"),inventory=J("import_inventory.json"),endpoints=J("endpoint_statements.json"),readback=J("Root_API/source_path_readback.json");
 S.inherited_modules=clone(inventory.accepted_modules);S.modules=null;S.pending_module=clone(inventory.pending_modules[0]);
 S.direct=clone(inventory.direct_p196_imports);S.endpoints=A.endpoints.slice();
 S.naming_pairs=[["NativeSampleUnitContinuation","NativeSampleFactsCertificate"],["native_sample_unit_continuation","native_sample_facts_certificate"],["native-sample-unit-continuation","native-sample-facts-certificate"],["NATIVE_SAMPLE_UNIT_CONTINUATION","NATIVE_SAMPLE_FACTS_CERTIFICATE"],["SAMPLE_UNIT_CONTINUATION","SAMPLE_FACTS_CERTIFICATE"],["SAMPLE_UNIT_IMPORT","SAMPLE_FACTS_IMPORT"]];
 S.source_pin=alias("compile_source/NativeSampleFactsCertificate.lean.txt",file("new_source").pin);
 S.api_pin=alias("compile_source/independent_source_API_review.json",file("source_API").pin);
 S.Root_API_pin=alias("reference/current_source_Root_API_review.json",file("source_API").pin);
 S.current_source_review_count=1;
 S.current_source_review_roles={independent_peer:"Root",exact_same_Root_record_aliases:[S.api_pin.path,S.Root_API_pin.path],separate_Root_adoption_claimed:false};
 for(const[path,key]of [
  ["reference/current_source_proof_API.json","proof_api.json"],
  ["reference/current_source_review_request.json","review_request.json"],
  ["reference/current_source_manifest.json","source_manifest.json"],
  ["reference/current_source_semantic_contract.json","semantic_contract.json"],
  ["reference/current_source_mapping.json","source_mapping.json"],
  ["reference/current_source_frozen_import_inventory.json","import_inventory.json"],
  ["reference/current_source_API_comparisons.json","Root_API/current_source_comparisons.json"],
  ["reference/current_source_API_semantic_review.json","Root_API/semantic_review.json"],
  ["reference/current_source_path_readback.json","Root_API/source_path_readback.json"]
 ])alias(path,file(key).pin);
 const parentFiles=M.files.map(p=>({path:p.path,...clean(p)}));
 for(const key of M.excluded_control_files)parentFiles.push({path:key,...clean(file(key).pin)});
 parentFiles.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const observed=new Map(readback.comparisons.map(x=>[x.path,x]));
 check("new_parent_49_source_paths_bind_genuine_Root_readback",readback.commit===C.source_commit&&readback.tree===C.source_tree&&readback.complete_scope===true&&readback.path_count===49&&parentFiles.length===49&&observed.size===49&&parentFiles.every(p=>{const r=observed.get(p.path);return r&&r.exact===true&&r.git_blob===p.git_blob&&r.sha256===p.sha256&&r.bytes===p.bytes;}),{source_commit:C.source_commit,Root_readback:file("Root_API/source_path_readback.json").pin,old_Root_comparisons_replayed:0});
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