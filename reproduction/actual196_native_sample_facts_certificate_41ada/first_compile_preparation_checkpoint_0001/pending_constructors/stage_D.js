function(S,F,H,make) {
 const {clone,need,check,json,rename,derive}=make(S,F,H),C=S.constants,N=S.counts;
 const clean=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),old=p=>JSON.parse(F.bodies[F.mapping[p].git_blob]),oldPlan=old("plan.json");
 need(S.completed_stages.at(-1)==="C2_CURRENT_DEPENDENCY_GUARD_AND_PROTOCOL_SOURCE","Current guard and decoder contracts required");
 S.constructor_data_invocations++;
 const directLine="        'native_cache_trace_full_acceptance_sha256': plan['native_cache_trace_full_acceptance_sha256'],\n";
 S.coordinator_template_pairs=[
  ["fresh three-endpoint audit","fresh two-endpoint audit",1],
  [JSON.stringify(oldPlan.endpoints),JSON.stringify(S.endpoints),1],...S.naming_pairs,
  ["PROTECTED_COUNT = int('117')","PROTECTED_COUNT = int('"+N.protected_paths+"')",1],
  ["== 39","== 40"],["== 38","== 39"],
  ["'accepted_dependencies': 38","'accepted_dependencies': 39",1],
  ["review['endpoint_count'] == 3","review['endpoint_count'] == 2",1],
  ["plan['endpoint_count'] == 3","plan['endpoint_count'] == 2",1],
  ["len(parent_inventory['files']) == 31","len(parent_inventory['files']) == 49",1],
  ["14346",String(S.source_pin.bytes),5],
  [F.manifest.source.sha256,S.source_pin.sha256,1],[F.manifest.source_api.sha256,S.api_pin.sha256,1],
  ["official['fresh_endpoint_audits'] == 3","official['fresh_endpoint_audits'] == 2",1],
  ["'fresh_endpoint_audits': 3","'fresh_endpoint_audits': 2",1],
  ["sample_unit_current_accepted_dependencies","sample_facts_current_accepted_dependencies",1],
  ["source_Root_API_adoption_sha256","source_Root_API_review_sha256"],
  ["PASS_EXACT_ACCEPTED_NATIVE_LABEL_AND_CACHE_FULL_SAMPLE_FACTS_IMPORT_BINDING",
   "PASS_EXACT_ACCEPTED_SAMPLE_UNIT_FULL_SAMPLE_FACTS_IMPORT_BINDING",1],
  [directLine,directLine+"        'native_sample_unit_full_acceptance_sha256': plan['native_sample_unit_full_acceptance_sha256'],\n",1]
 ];
 S.coordinator_template_pin=derive("run_first_compile.py.template",S.coordinator_template_pairs,{tag:"coordinator_template"});
 const plan=JSON.parse(rename(JSON.stringify(oldPlan)));
 delete plan.source_Root_API_adoption_sha256;delete plan.source_API_Root_adoption;
 Object.assign(plan,{schema:"p196-native-sample-facts-certificate-first-compile-and-official-plan-v1",
  status:"BOUND_39_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION",
  package:C.prefix,branch:C.branch,workflow_path:C.workflow,module:C.module,endpoint_count:2,endpoints:S.endpoints,
  source_sha256:S.source_pin.sha256,source_git_blob:S.source_pin.git_blob,source_bytes:S.source_pin.bytes,
  compile_preparation_commit:C.source_commit,parent_source_prefix:C.source_prefix,parent_source_files:49,
  parent_source_inventory_sha256:S.parent_inventory_pin.sha256,
  accepted_dependencies:39,required_dependencies:39,pending_full_dependencies:0,target_closure:40,physical_import_paths:78,
  protected_paths:N.protected_paths,prospective_compile_protection_entries:N.compile_protections,
  prospective_official_protection_entries:N.official_protections,distinct_payloads:N.distinct_payloads,
  inherited_protected_paths:117,inherited_payload_locators:115,inherited_checkout_payloads:85,
  checkout_payload_count:N.checkout_payloads,checkout_payload_bytes:N.checkout_bytes,checkout_payload_tree:S.index.git_tree,
  checkout_maximum_payload_bytes:N.checkout_maximum,
  source_api_review_commit:C.source_API_commit,source_api_review_sha256:S.api_pin.sha256,
  source_preparation_review_sha256:S.api_pin.sha256,planned_fresh_endpoint_count:2,
  source_Root_API_review_sha256:S.Root_API_pin.sha256,source_API_Root_review:{commit:C.Root_API_commit,...clean(S.Root_API_pin)},
  current_source_review_count:1,separate_Root_source_API_adoption_claimed:false,
  native_sample_unit_full_acceptance_sha256:S.fulls[0].sha256,
  source_freeze_dependency_inventory:{accepted:38,pending:1,raw_source_review_preserved:true,current_operations_pending:0}});
 const bindings={restorer_sha256:S.restorer_pin,installer_sha256:S.installer_pin,requirements_sha256:S.requirements_pin,harness_sha256:S.harness_pin,
  execution_inputs_sha256:S.inputs_pin,workflow_sha256:S.workflow_pin,dependency_guard_sha256:S.guard_pin,compile_contract_sha256:S.contract_pin,
  endpoint_plan_sha256:S.endpoint_pin,inventory_sha256:S.inventory_pin,accepted_import_receipt_sha256:S.accepted_pin,
  checkout_payload_index_sha256:S.index_pin,checkout_transport_contract_sha256:S.transport_pin,restoration_additions_sha256:S.additions_pin,
  official_wrapper_sha256:S.official_wrapper_pin,official_helper_sha256:S.official_helper_pin,stdout_producer_sha256:S.producer_pin,
  owned_decoder_source_sha256:S.decoder_pin,owned_decoder_contract_sha256:S.decoder_contract_pin,
  expected_official_protection_shape_sha256:S.shape_pin};
 for(const[k,p]of Object.entries(bindings))plan[k]=p.sha256;
 const compileFiles=oldPlan.compile_source_files.map(p=>p.path.replace("NativeSampleUnitContinuation","NativeSampleFactsCertificate"));
 plan.compile_source_files=compileFiles.map(path=>{const p=S.mapping["compile_source/"+path];need(p,"Real current compile source alias: "+path);return{path,bytes:p.bytes,sha256:p.sha256};});S.compile_paths=compileFiles;
 plan.fresh_imported_audit_query="import "+C.module+"\n"+S.endpoints.map(name=>"#print axioms "+name+"\n").join("");
 plan.historical_prior_donor_operations=clone(oldPlan.donor_operations);
 plan.donor_operations={commit:C.donor_commit,tree:C.donor_tree,owned_tree:F.owned_tree,prefix:C.donor_prefix,manifest:clean(F.mapping["source_manifest.json"]),
  original_imports:38,original_paths:117,original_payloads:115,original_checkout_payloads:85,prior_source_evidence_retained_without_replay:true};
 plan.current_snapshot_and_parent_copy_distinct={protected_source:S.snapshot_destination,parent_copy:C.root+"/"+C.runtime+"/prepared_source/NativeSampleFactsCertificate.lean.txt"};
 S.plan=plan;S.plan_pin=json("plan.json",plan);
 S.coordinator_pin=derive("run_first_compile.py",[...S.coordinator_template_pairs,
  ["PLAN_SHA = '"+F.mapping["plan.json"].sha256+"'","PLAN_SHA = '"+S.plan_pin.sha256+"'",1]],{tag:"coordinator"});
 check("new_coordinator_equals_frozen_template_with_current_plan",S.bodies[S.coordinator_pin.git_blob]===S.bodies[S.coordinator_template_pin.git_blob].replace("__PLAN_SHA256__",S.plan_pin.sha256),{plan:S.plan_pin,coordinator:S.coordinator_pin});
 const coordinator=S.bodies[S.coordinator_pin.git_blob],block=coordinator.slice(coordinator.indexOf("    bindings = {"),coordinator.indexOf("    for key, value in bindings.items():"));
 const keys=[...block.matchAll(/^\s{8}'([^']+)':/gm)].map(x=>x[1]);S.dispatch_keys=keys;
 need(keys.length===27&&new Set(keys).size===27,"27 exact current dispatch digests");
 S.dispatch_bindings=Object.fromEntries(keys.map(k=>[k,k==="plan_sha256"?S.plan_pin.sha256:k==="coordinator_sha256"?S.coordinator_pin.sha256:k==="source_manifest_sha256"?null:plan[k]]));
 need(Object.entries(S.dispatch_bindings).every(([k,v])=>k==="source_manifest_sha256"||/^[0-9a-f]{64}$/.test(v)),"All non-self current dispatch digests");
 const dispatch=JSON.parse(rename(JSON.stringify(old("activation_dispatch_contract.json"))));
 Object.assign(dispatch,{repository:C.repository,branch:C.branch,workflow:C.workflow,package:C.prefix,digest_key_count:keys.length,digest_bindings:S.dispatch_bindings});
 dispatch.independent_review_consumers=[...new Set(dispatch.independent_review_consumers.map(x=>x==="source_Root_API_adoption_sha256"?"source_Root_API_review_sha256":x).concat(["native_sample_unit_full_acceptance_sha256"]))];
 S.dispatch_contract=dispatch;S.dispatch_pin=json("activation_dispatch_contract.json",dispatch);
 check("new_report_import_and_endpoint_literals_current",coordinator.includes("'accepted_dependencies': 39")&&coordinator.includes("'fresh_endpoint_audits': 2")&&
  plan.accepted_dependencies===39&&plan.endpoint_count===2,{report_imports:39,report_endpoints:2});
 check("new_target_resource_limits_exact",plan.first_timeout_seconds===60&&plan.official_timeout_per_step===60&&plan.address_space_limit_bytes===8589934592&&
  plan.lean_threads===1&&plan.stack_kib===262144&&plan.warning_as_error===true,{seconds:60,memory_bytes:8589934592,threads:1,stack_kib:262144});
 S.completed_stages.push("D_FROZEN_CURRENT_COORDINATOR_PLAN_AND_DISPATCH");return S;
}