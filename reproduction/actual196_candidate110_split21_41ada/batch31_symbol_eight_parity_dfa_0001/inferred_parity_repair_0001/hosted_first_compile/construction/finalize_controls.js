function finalizeCanonicalInferredControls(d,s1,s2,c,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),j=x=>JSON.stringify(x,null,2)+"\n",f=clone(s2.files);
 const put=(p,r)=>f[p]={raw:r,pin:H.pinText(r)},json=(p,v)=>put(p,j(v)),desc=p=>({path:p,...f[p].pin});
 const tx=t=>s2.common_changes.reduce((r,[a,b])=>r.split(a).join(b),t);
 function rebind(v,key=""){
  if(/^(donor$|donor_|accepted_donor$|prior_|historical_|old_|closed_)/.test(key))return clone(v);
  if(typeof v==="string")return tx(v);
  if(Array.isArray(v))return v.map(x=>rebind(x));
  if(v&&typeof v==="object"){
   const out=Object.fromEntries(Object.entries(v).map(([k,x])=>[k,rebind(x,k)]));
   for(const[a,b]of[[d.config.source,c.source],[d.config.source_API,c.source_API],[d.config.Root_source_API,c.Root_source_API]])if(v.sha256===a.sha256){for(const k of ["bytes","sha256","git_blob"])if(k in out)out[k]=b[k];}
   return out;
  }return v;
 }
 function from(p){if(typeof d.files[p]?.raw!=="string")throw Error("Missing control donor "+p);return rebind(JSON.parse(d.files[p].raw));}
 function refresh(v){
  if(Array.isArray(v))return v.map(refresh);
  if(v&&typeof v==="object"){
   const out=Object.fromEntries(Object.entries(v).map(([k,x])=>[k,/^(donor$|donor_|accepted_donor$|prior_|historical_|old_|closed_)/.test(k)?clone(x):refresh(x)]));
   if(typeof out.path==="string"&&f[out.path]&&("sha256"in out||"bytes"in out||"git_blob"in out)){
    for(const k of ["bytes","sha256","git_blob"])if(k in out)out[k]=f[out.path].pin[k];
   }return out;
  }return v;
 }
 const projection=from("owned_decoder/role_projection.json");
 projection.schema="p196.canonical_inferred_parity_repair1.exact_current_role_projection.v1";
 projection.producer={...projection.producer,...desc("print_retained_diagnostics.py")};
 projection.decoder={...projection.decoder,...desc("owned_decoder/decode_owned_original.js"),function_name:c.decoder_function};
 json("owned_decoder/role_projection.json",projection);
 const protocols={};
 for(const p of ["owned_decoder/binding_contract.json","original_intake_contract.json","stdout_export_contract.json"]){
  let v=from(p);
  v.schema="p196.canonical_inferred_parity_repair1."+({"owned_decoder/binding_contract.json":"owned_decoder_binding","original_intake_contract.json":"original_intake_contract","stdout_export_contract.json":"stdout_export_contract"}[p])+".v1";
  v.operations_scope=c.operations_scope;v.source=clone(c.source);v.source_commit=c.source_commit;
  v.current_source_API=clone(c.source_API);v.current_Root_source_API=clone(c.Root_source_API);
  v.current_genuine_FULL_dependencies={accepted_now:16,required_before_activation:16,pending_FULL_dependencies:0,target_closure:17,GenericLength_FULL:clone(c.GenericLength_FULL),Parity_FULL:clone(c.genuine_Parity_FULL),Packing_FULL:clone(c.Packing_FULL),Packing_object:clone(c.Packing_object)};
  v.closed_prior_scopes=clone(c.closed_prior_scopes);
  if(v.scope)Object.assign(v.scope,{source:clone(c.source),endpoint_count:6,endpoints:clone(c.endpoints),direct_imports:clone(c.direct_imports),accepted_dependencies:16,required_dependencies:16,prospective_target_closure:17,pending_FULL_dependencies:0});
  if(v.source_API_and_closure_gate)v.source_API_and_closure_gate={source_API:clone(c.source_API),Root_source_API:clone(c.Root_source_API),accepted_dependencies:16,target_closure:17,pending_FULL_dependencies:0,extra_FULL_reviews:clone(s1.binding.extra_FULL_reviews)};
  if("current_dependency_guard_sha256"in v)v.current_dependency_guard_sha256=f["require_actual_dependencies.py"].pin.sha256;
  if("prior_subject_originals"in v)v.prior_subject_originals=3;
  if("current_plan_binding"in v)v.current_plan_binding="The new current plan and manifest are bound by exact outer requests, publication companion and later Root dispatch; all sixteen dependency FULL gates are resolved. Actual run/source/job/object fields remain null.";
  v=refresh(v);protocols[p]=v;json(p,v);
 }
 const budget=from("metadata/first_attempt_budget.json");
 Object.assign(budget,{schema:"p196.canonical_inferred_parity_repair1.first_attempt_budget.v1",operations_scope:c.operations_scope,source:clone(c.source),source_API:clone(c.source_API),Root_source_API:clone(c.Root_source_API),old_target_attempts:3,prior_operations_attempts:3,prior_Lean_compiler_invocations:2,closed_prior_scopes:clone(c.closed_prior_scopes),resource_measurements:null});
 budget.rationale="One changed-source Inferred parity repair target compile, same produced object kernel verification, and fresh six-endpoint imported axiom audit. All 16 accepted import source/object pairs are reused from exact custody. The prior precompiler failure and both dependent-match compiler errors remain closed; no accepted proof is replayed. Limits are unchanged finite reservations, not runtime predictions.";
 budget.old_target_attempts_meaning="Three prior hosted scopes: one precompiler guard failure and two actual Lean compiler errors for the12184 and12060 sources; all original/observer/decoder scopes permanently closed.";
 json("metadata/first_attempt_budget.json",budget);
 const plan=from("plan.json");
 Object.assign(plan,{source_bytes:c.source.bytes,source_sha256:c.source.sha256,source_git_blob:c.source.git_blob,compile_preparation_commit:c.source_commit,parent_source_prefix:c.source_prefix,parent_source_files:clone(s1.parentInventory.files),parent_source_inventory_sha256:f["history/parent_source_inventory.json"].pin.sha256,checkout_payload_bytes:s1.index.total_payload_bytes,checkout_payload_tree:s1.index.git_tree,operations_scope:c.operations_scope,old_target_attempts:3,prior_Lean_compiler_invocations:2,prior_official_helper_invocations:0,prior_target_failure_kind:"PRECOMPILER_GUARD_AND_TWO_DEPENDENT_OPTION_MATCH_COMPILER_ERRORS",closed_prior_scopes:clone(c.closed_prior_scopes),source_API_unique_authority_count:2,current_source_API_schema:c.source_API.schema,current_Root_source_API_schema:c.Root_source_API.schema,current_source_API_required_status:c.source_API.status,current_Root_source_API_required_status:c.Root_source_API.status,prospective_current_source_API_required_status:c.source_API.status,source_api_review_commit:c.source_API.commit,Root_source_API_commit:c.Root_source_API.commit,source_changed_from_prior_failed_attempt:true,current_exact_source_matches_reviewed_repair:true});
 plan.old_target_attempts_meaning=budget.old_target_attempts_meaning;
 plan.fresh_scope_isolation={new_branch:true,new_workflow:true,new_concurrency_group:true,new_runtime_directory:true,new_staging_directory:true,new_actual_tuple_required:true,old_scope_reentry:false,accepted_import_pairs_unchanged:true,current_source_and_API_payloads_updated:true};
 plan.materialized_remaining_controls={immediate_donor:d.publication.commit,programs:10,official_helper_unchanged:true,donor_independent_review_pending:false,old_control_executions:0};
 plan.current_operations_donor=clone(c.current_operations_donor);
 plan.owned_stdout_decoder={...plan.owned_stdout_decoder,...desc("owned_decoder/decode_owned_original.js"),function_name:c.decoder_function};
 plan.stdout_diagnostic.sha256=f["print_retained_diagnostics.py"].pin.sha256;plan.stdout_diagnostic.schema=c.protocol;
 const mapping={};
 for(const[k,v]of Object.entries(d.plan))if(k.endsWith("_sha256")&&typeof v==="string"){
  const candidates=Object.entries(d.files).filter(([p,r])=>r.pin.sha256===v&&f[p]&&!/^(checkout_payloads|history)/.test(p)).map(([p])=>p);
  if(candidates.length)mapping[k]=candidates.includes("compile_source/independent_source_API_review.json")?"compile_source/independent_source_API_review.json":candidates.includes("reference/current_Root_source_API_review.json")?"reference/current_Root_source_API_review.json":candidates.includes("compile_source/Batch31SymbolEightParityDFA0001.lean.txt")?"compile_source/Batch31SymbolEightParityDFA0001.lean.txt":candidates[0];
 }
 mapping.parent_source_inventory_sha256="history/parent_source_inventory.json";
 for(const[k,p]of Object.entries(mapping))plan[k]=f[p].pin.sha256;
 plan.compile_source_files=Object.keys(f).filter(p=>p.startsWith("compile_source/")).sort().map(p=>({path:p.slice(15),...f[p].pin}));
 json("plan.json",plan);
 const programs=clone(s2.programs),records=clone(s2.records),coordinator=records.find(x=>x.path==="run_first_compile.py");
 const token="__CURRENT_INFERRED_PARITY_REPAIR_PLAN_SHA256__",before=f[coordinator.path].raw;
 if(before.split(token).length!==2)throw Error("Exact pending plan token");
 const positions=[before.indexOf(token)],after=f["plan.json"].pin.sha256;
 coordinator.operations.push({before:token,after,label:"Final exact new plan digest",count:1,positions});
 put(coordinator.path,before.replace(token,after));programs[coordinator.path]=clone(f[coordinator.path]);
 coordinator.current=clone(f[coordinator.path].pin);coordinator.operation_count++;coordinator.substitution_count++;
 const derivations={schema:"p196.canonical_inferred_parity_repair1.exact_program_derivatives.v1",donor:clone(c.current_operations_donor),program_count:records.length,changed_programs:records.filter(x=>x.before.git_blob!==x.current.git_blob).length,operation_count:records.reduce((n,x)=>n+x.operation_count,0),substitution_count:records.reduce((n,x)=>n+x.substitution_count,0),programs:records,metadata_only:true,subject_calls:0,old_comparison_replays:0};
 json("metadata/program_source_derivations.json",derivations);
 const dispatch=from("metadata/named_dispatch_fields.json");dispatch.schema="p196.canonical_inferred_parity_repair1.named_dispatch_fields.v1";dispatch.operations_scope=c.operations_scope;
 for(const row of dispatch.bindings){if(row.path==="source_manifest.json"){row.identity=null;row.binding="RUNTIME_HASH_OF_CURRENT_MANIFEST_SELF_HASH_EXCLUDED";}else{if(!f[row.path])throw Error("Missing current dispatch path "+row.path);row.identity=clone(f[row.path].pin);}}
 json("metadata/named_dispatch_fields.json",dispatch);
 const consumed=from("metadata/runtime_review_consumer_requirements.json");consumed.schema="p196.canonical_inferred_parity_repair1.runtime_review_consumer_requirements.v1";consumed.operations_scope=c.operations_scope;consumed.coordinator=desc("run_first_compile.py");
 json("metadata/runtime_review_consumer_requirements.json",consumed);
 const activation=from("activation_dispatch_contract.json");Object.assign(activation,{schema:"p196.canonical_inferred_parity_repair1.activation_dispatch_contract.v1",operations_scope:c.operations_scope,source:clone(c.source),source_commit:c.source_commit,workflow_draft:desc("workflow.yml.draft"),bindings:clone(dispatch.bindings),field_count:27,closed_prior_scopes:clone(c.closed_prior_scopes)});json("activation_dispatch_contract.json",activation);
 const scope={schema:"p196.canonical_inferred_parity_repair1.scope_and_acceptance.v1",status:"SOURCE_ONLY_CURRENT_BINDINGS_COMPLETE_INDEPENDENT_REVIEW_PENDING",operations_scope:c.operations_scope,module:c.module,namespace:c.namespace,source:clone(c.source),source_commit:c.source_commit,parent_source_prefix:c.source_prefix,parent_source_files:13,source_API:clone(c.source_API),Root_source_API:clone(c.Root_source_API),counts:clone(s1.counts),resources:clone(c.resources),pending_dependency_inventory_type:"JSON_ARRAY",pending_dependency_inventory_value:[],source_changed_from_prior_failed_attempt:true,current_exact_source_unchanged_from_accepted_repair:true,ordered_endpoints:clone(c.endpoints),current_genuine_FULL_imports:clone(s1.binding.extra_FULL_reviews),closed_prior_scopes:clone(c.closed_prior_scopes),activation_owner:"Root",actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,source_only:true,compiled:false,full_kernel_acceptance:false,execution_authorized:false,all_subject_calls:0,mathematical_scope:clone(plan.current_mathematical_scope),axiom_policy:clone(s2.compile_contract.axiom_policy),P196:"UNRESOLVED"};
 json("scope_and_acceptance_contract.json",scope);
 const boundary={schema:"p196.canonical_inferred_parity_repair1.source_only_boundary.v1",status:"SOURCE_ONLY_ALL_CURRENT_IMPORTS_BOUND_TARGET_UNCOMPILED",operations_scope:c.operations_scope,module:c.module,source:clone(c.source),source_commit:c.source_commit,accepted_dependencies:16,target_closure:17,protected_paths:44,payload_locators:44,compile_protections:45,official_protections:67,ordered_endpoints:clone(c.endpoints),source_API_records_distinct:true,source_API_roles_alias_one_exact_Root_record:false,current_source_matches_accepted_repair:true,source_changed_from_prior_failed_attempt:true,original_intake_scope_unallocated:true,old_actual_scopes_closed:clone(c.closed_prior_scopes),actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,compiler_calls:0,kernel_calls:0,source_body_calls:0,finite_predicate_calls:0,search_calls:0,original_calls:0,observer_calls:0,decoder_calls:0,archive_calls:0,workflow_activations:0,ref_calls:0,full_kernel_acceptance:false,execution_authorized:false,activation_owner:"Root",P196:"UNRESOLVED"};
 json("source_only_boundary.json",boundary);
 json("metadata/current_construction_config.json",c);
 json("metadata/current_api_publication_binding.json",{schema:"p196.canonical_inferred_parity_repair1.current_api_publication_binding.v1",status:"EXACT_CURRENT_SOURCE_API_AND_IMPORT_FULL_PUBLICATIONS_BOUND",current_publication:clone(s1.publication),independent_source_API:clone(c.source_API),Root_source_API:clone(c.Root_source_API),current_FULL_dependencies:clone(s1.binding.extra_FULL_reviews),historical_source_flags_preserved:true,subject_calls:0});
 json("metadata/current_source_API_binding.json",{schema:"p196.canonical_inferred_parity_repair1.current_source_API_binding.v1",status:"DISTINCT_CURRENT_SOURCE_API_RECORDS_BOUND_NO_TARGET_PROOF_CLAIM",source:clone(c.source),current_publication:clone(s1.publication),peer:c.source_API,Root:c.Root_source_API,peer_required_fields:c.current_source_API_selectors,Root_required_fields:c.current_Root_API_selectors,unique_authorities:2,peer_comparisons:131,peer_observations:7,Root_comparisons:215,adopted_without_replay:true,source_only:true,full_kernel_acceptance:false});
 const compatibility={schema:"p196.canonical_inferred_parity_repair1.consumed_contracts.v1",source_manifest_schema:"p196-hosted-rolling-pair-residue-memory-0001-source-manifest-v1",accepted_import_receipt_schema:JSON.parse(f["accepted_imports.json"].raw).schema,inherited_schema_strings_are_strict_consumed_contracts:true,current_peer_schema:c.source_API.schema,current_Root_schema:c.Root_source_API.schema,current_peer_status:c.source_API.status,current_Root_status:c.Root_source_API.status,current_requirements_status:c.proposed_strict_restoration_status,current_source_API_selectors:clone(c.current_source_API_selectors),current_Root_API_selectors:clone(c.current_Root_API_selectors),strict_direct_imports:clone(c.direct_imports),operative_import_pair_paths:32,operative_restoration_paths:44,parent_inventory_commit_key:"commit",parent_source_files:13,parent_source_prefix:c.source_prefix,pending_dependency_inventory_type:"JSON_ARRAY",pending_dependency_inventory_value:[],exact_consumers:["run_first_compile.py","official/run_same_object.py"],numeric_zero_and_nonempty_arrays_rejected:true,source_predicate_calls:0,official_helper_unchanged:true};
 json("metadata/compatibility_contracts.json",compatibility);
 json("metadata/retained_acceptance.json",{schema:"p196.canonical_inferred_parity_repair1.retained_acceptance.v1",current_operations_donor:clone(c.current_operations_donor),source_API_peer:c.source_API,source_API_Root:c.Root_source_API,peer_source_checks_adopted:131,peer_source_observations_adopted:7,Root_source_checks_adopted:215,closed_prior_scopes:clone(c.closed_prior_scopes),prior_comparisons_replayed:0,current_subject_calls:0});
 for(const p of Object.keys(programs))f["donor/"+p]=clone(d.files[p]);
 for(const p of ["plan.json","requirements.json","source_manifest.json","review_request.json","owned_decoder/review_request.json","acceptance_contracts.json","metadata/first_attempt_budget.json"])f["donor/"+p]=clone(d.files[p]);
 json("metadata/current_dependency_readiness.json",{schema:"p196.canonical_inferred_parity_repair1.current_dependency_readiness.v1",source:clone(c.source),accepted_dependencies:16,required_dependencies:16,pending_full_dependency_modules:[],target_closure:17,import_inventory:desc("compile_source/harness/import_inventory.json"),accepted_imports:desc("accepted_imports.json"),genuine_extra_FULL_reviews:clone(s1.binding.extra_FULL_reviews),target_compiled:false,activation_authorized:false,source_only:true});
 return {files:f,config:clone(c),counts:clone(s1.counts),plan,plan_field_files:mapping,compile_contract:clone(s2.compile_contract),programs,derivations,dispatch,protocols,projection,scope,boundary,compatibility,metadata_only:true,subject_calls:0,plan_binding_pending:false};
}
return finalizeCanonicalInferredControls;