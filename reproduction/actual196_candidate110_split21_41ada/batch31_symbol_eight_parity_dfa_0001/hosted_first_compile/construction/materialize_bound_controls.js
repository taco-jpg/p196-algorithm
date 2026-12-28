return function materializeCanonicalControls(r,s,d,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),j=x=>JSON.stringify(x,null,2)+"\n";
 const put=(path,raw)=>{r.files[path]={raw,pin:H.pinText(raw)};return r.files[path];},json=(path,v)=>put(path,j(v));
 const c=r.cfg, f=r.files, stages=[], programs=clone(s.programs);
 const desc=path=>({path,...f[path].pin});
 const patch=(path,ops)=>{
   const before=programs[path], applied=[];let raw=before.raw;
   for(const [old,replacement,expected] of ops){
     const count=raw.split(old).length-1;if(count!==expected)throw Error("Token count "+path+" "+old+" "+count);
     applied.push({old,replacement,count,label:"Bind exact current immutable metadata"});raw=raw.split(old).join(replacement);
   }
   let forward=before.raw;const frames=[];for(const op of applied){const positions=[];let at=0;while((at=forward.indexOf(op.old,at))>=0){positions.push(at);at+=op.old.length;}frames.push({positions,old:op.old,replacement:op.replacement});forward=forward.split(op.old).join(op.replacement);}if(forward!==raw)throw Error('Token forward '+path);let inverse=raw;for(const frame of frames.reverse()){for(let i=frame.positions.length-1;i>=0;i--){const at=frame.positions[i]+i*(frame.replacement.length-frame.old.length);if(inverse.slice(at,at+frame.replacement.length)!==frame.replacement)throw Error('Token inverse span '+path);inverse=inverse.slice(0,at)+frame.old+inverse.slice(at+frame.replacement.length);}}if(inverse!==before.raw)throw Error('Token inverse '+path);
   programs[path]={raw,pin:H.pinText(raw)};
   stages.push({path,before:before.pin,after:programs[path].pin,operations:applied,operation_count:applied.length,substitution_count:applied.reduce((a,x)=>a+x.count,0),inverse_exact:true,subject_evaluated:false});
   f[path]=clone(programs[path]);return programs[path];
 };
 for(const [path,v]of Object.entries(programs))f[path]=clone(v);
 patch("compile_source/harness/compile_new_module.py",[
   ["__PENDING_CURRENT_ACCEPTED_IMPORT_RECEIPT_SHA256__",f["accepted_imports.json"].pin.sha256,1],
   ["__PENDING_CURRENT_EXECUTION_INPUTS_SHA256__",f["compile_source/harness/execution_inputs.json"].pin.sha256,1]]);
 const cc=clone(s.pending_data.compile_contract);
 cc.status=cc.required_final_status;delete cc.required_final_status;cc.accepted_dependencies_now=16;
 cc.additional_import_FULL_contracts.Packing=c.Packing_FULL.commit;
 for(const [key,path]of [["harness_sha256","compile_source/harness/compile_new_module.py"],["execution_inputs_sha256","compile_source/harness/execution_inputs.json"],["inventory_sha256","compile_source/harness/import_inventory.json"],["endpoint_plan_sha256","compile_source/harness/endpoint_plan.json"],["requirements_sha256","requirements.json"],["accepted_import_receipt_sha256","accepted_imports.json"]])cc[key]=f[path].pin.sha256;
 json("compile_source/first_compile_contract.json",cc);
 patch("install_new_source.py",[["__PENDING_CURRENT_COMPILE_CONTRACT_SHA256__",f["compile_source/first_compile_contract.json"].pin.sha256,1]]);
 const idx=r.inputs.checkout_index;
 patch("restore_inputs.py",[
   ["__PENDING_CURRENT_REQUIREMENTS_SHA256__",f["requirements.json"].pin.sha256,2],
   ["__PENDING_CURRENT_CHECKOUT_INDEX_SHA256__",f["checkout_payload_index.json"].pin.sha256,1],
   ["__PENDING_CURRENT_CHECKOUT_INDEX_BYTES__",String(f["checkout_payload_index.json"].pin.bytes),1],
   ["__PENDING_CURRENT_CHECKOUT_TREE__",idx.git_tree,1],
   ["__PENDING_CURRENT_CHECKOUT_TOTAL_BYTES__",String(idx.total_payload_bytes),1],
   ["__PENDING_CURRENT_CHECKOUT_MAXIMUM_BYTES__",String(idx.maximum_payload_bytes),1]]);
 const currentDeps={accepted_now:16,required_before_activation:16,pending_FULL_dependencies:0,target_closure:17,GenericLength_FULL:clone(c.GenericLength_FULL),Parity_FULL:clone(c.genuine_Parity_FULL),Packing_FULL:clone(c.Packing_FULL),Packing_object:clone(c.Packing_object)};
 const projection=clone(s.pending_protocol.projection);
 projection.status="FROZEN_CURRENT_ROLE_PATHS_SOURCE_ONLY_NOT_ACTIVATED";
 projection.producer={...projection.producer,...desc("print_retained_diagnostics.py")};
 projection.decoder={...projection.decoder,...desc("owned_decoder/decode_owned_original.js")};
 json("owned_decoder/role_projection.json",projection);
 const protocols={};
 for(const path of ["owned_decoder/binding_contract.json","original_intake_contract.json","stdout_export_contract.json"]){
   const v=clone(s.pending_protocol[path]);v.status=path==="owned_decoder/binding_contract.json"?"FROZEN_CURRENT_SOURCE_DECODER_BINDING_INDEPENDENT_REVIEW_PENDING":"FROZEN_CURRENT_SOURCE_API_AND_16_FULL_IMPORTS_BOUND_SOURCE_ONLY";
   v.current_genuine_FULL_dependencies=clone(currentDeps);
   v.dependency_binding_status=c.proposed_strict_restoration_status;
   v.source_API_binding_status="BOUND_EXACT_PUBLISHED_CANONICAL_SOURCE_API_AND_ALL_16_FULL_IMPORTS";
   v.producer={...v.producer,...desc("print_retained_diagnostics.py")};
   v.decoder={...v.decoder,...desc("owned_decoder/decode_owned_original.js")};
   if(v.current_role_projection)v.current_role_projection=desc("owned_decoder/role_projection.json");
   if(v.fixed_role_projection)v.fixed_role_projection=desc("owned_decoder/role_projection.json");
   if("current_dependency_guard_sha256"in v)v.current_dependency_guard_sha256=f["require_actual_dependencies.py"].pin.sha256;
   if(v.scope)Object.assign(v.scope,{module:c.module,source:clone(c.source),endpoint_count:6,endpoints:clone(c.endpoints),direct_imports:clone(c.direct_imports),accepted_dependencies:16,required_dependencies:16,prospective_target_closure:17,pending_FULL_dependencies:0,dependency_binding_status:c.proposed_strict_restoration_status});
   if(v.source_API_and_closure_gate)v.source_API_and_closure_gate={source_API:clone(c.source_API),Root_source_API:clone(c.Root_source_API),accepted_dependencies:16,target_closure:17,pending_FULL_dependencies:0,extra_FULL_reviews:clone(r.binding.extra_FULL_reviews)};
   protocols[path]=v;json(path,v);
 }
 const budget=clone(JSON.parse(d.files["metadata/first_attempt_budget.json"].raw));
 budget.schema="p196.canonical_symbol8_DFA12184.first_attempt_budget.v1";
 budget.source=clone(c.source);budget.source_API=clone(c.source_API);budget.Root_source_API=clone(c.Root_source_API);
 budget.rationale="One new canonical DFA12184 target compile and verification of the same produced object, with a fresh six-endpoint imported axiom audit. All 16 accepted import source/object pairs are restored from genuine custody; no accepted proof is rerun. Limits are finite reservations, not measured target predictions.";
 json("metadata/first_attempt_budget.json",budget);
 const plan=clone(s.pending_data.plan);plan.status=plan.required_final_status;delete plan.required_final_status;
 plan.accepted_dependencies=16;plan.pending_full_dependencies=0;plan.direct_full_acceptance_pending=false;
 plan.checkout_payload_bytes=idx.total_payload_bytes;plan.checkout_maximum_payload_bytes=idx.maximum_payload_bytes;plan.checkout_payload_tree=idx.git_tree;
 plan.extra_FULL_reviews=clone(r.binding.extra_FULL_reviews);
 plan.fresh_imported_audit_query="import "+c.module+"\n"+c.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n";
 const mapping=clone(d.plan_field_files);delete mapping.parity_FULL_review_sha256;
 mapping.first_attempt_budget_sha256="metadata/first_attempt_budget.json";
 for(const [key,path]of Object.entries(mapping)){if(!f[path])throw Error("Missing plan input "+path);plan[key]=f[path].pin.sha256;}
 plan.compile_source_files=Object.keys(f).filter(x=>x.startsWith("compile_source/")).sort().map(path=>({path:path.slice("compile_source/".length),...f[path].pin}));
 json("plan.json",plan);
 patch("run_first_compile.py",[["__PENDING_CURRENT_PLAN_SHA256__",f["plan.json"].pin.sha256,1]]);
 const derivations=clone(s.derivations);
 for(const item of derivations){
   const stage=stages.find(x=>x.path===item.path);
   if(stage)item.stages.push(clone(stage));
   item.current=clone(f[item.path].pin);item.complete_binding=true;
   item.inert_preparation_checkpoint={commit:r.checkpoint.commit,path:r.checkpoint.prefix+"/templates/"+item.path+".inert",...s.programs[item.path].pin};
 }
 const derived={schema:"p196.canonical_DFA12184.exact_program_derivatives.v1",donor:clone(c.donor_operations),inert_preparation:clone(r.checkpoint),programs:derivations,program_count:10,final_binding_operations:stages.reduce((a,x)=>a+x.operation_count,0),final_binding_substitutions:stages.reduce((a,x)=>a+x.substitution_count,0),all_subject_calls:0,previous_static_comparisons_replayed:0};
 json("metadata/program_source_derivations.json",derived);
 json("metadata/prospective_dependency_binding_delta.json",{schema:"p196.canonical_DFA12184.prospective_dependency_binding_delta.v1",checkpoint:clone(r.checkpoint),source_unchanged:true,resolved_dependency:c.Packing_FULL,actual_object:c.Packing_object,previous_accepted:15,current_accepted:16,current_pending:0,target_closure:17,final_binding_program_stages:stages,unchanged_programs:Object.keys(programs).filter(x=>!stages.some(y=>y.path===x)),old_proof_replays:0,target_execution_calls:0});
 const api=clone(JSON.parse(s.files["data/source_API_binding.json"].raw));
 api.current_readiness={accepted:16,pending:0,prospective:16,closure:17};
 api.current_extra_FULL_reviews=clone(r.binding.extra_FULL_reviews);
 json("metadata/current_source_API_binding.json",api);
 const scope={schema:"p196.canonical_symbol8_DFA12184.scope_and_acceptance.v1",status:"SOURCE_ONLY_CURRENT_BINDINGS_COMPLETE_INDEPENDENT_REVIEW_PENDING",module:c.module,namespace:c.namespace,source:clone(c.source),source_commit:c.source_commit,parent_source_prefix:c.source_prefix,parent_source_files:22,source_API_commit:c.source_API.commit,Root_source_API_commit:c.Root_source_API.commit,imports:16,closure:17,restoration_paths:44,payload_locators:44,compile_protection_paths:45,official_protection_paths:67,checkout_payloads:29,checkout_total_bytes:idx.total_payload_bytes,checkout_maximum_bytes:idx.maximum_payload_bytes,endpoint_count:6,endpoints:clone(c.endpoints),compile_seconds:120,kernel_seconds:120,audit_seconds:60,address_space_bytes:8589934592,threads:1,stack_kib:262144,warning_as_error:true,helper_byte_identity:clone(f["official/replay_owned_module.py"].pin),wrapper_explicit_limits:true,mathematical_scope:{canonical_DFA_source_API_bound:true,canonical_DFA_actual_compilation_pending:true,hdelta_remains_explicit:true,old_finite_coordinate_preserved:true,input_output_starts_independent:true,extra_consumed_once_on_output:true,None_and_Some0_operationally_distinct:true,new_Closed_Safe_labeling:false,numeric_legacy_universal_correctness:false,original196_seed_bridge:false,P196:"UNRESOLVED"},genuine_extra_FULL_reviews:clone(r.binding.extra_FULL_reviews),actual_compiled_object:null,actual_accepted_endpoints:null,full_kernel_acceptance:false,execution_authorized:false,activation_owner:"Root",successful_actual_evidence_requires:["One current target compile","Same produced object checked by the exact accepted checker","Fresh ordered six-endpoint axiom audit","Complete raw custody before semantic review","Independent actual evidence acceptance"],forbidden_inferences:["Provider success is not proof acceptance","Historical source/API pending fields are not current dependency status","Projection does not construct a new Closed/Safe labeling"],all_subject_calls:0,P196:"UNRESOLVED"};
 json("scope_and_acceptance_contract.json",scope);
 const boundary={schema:"p196.canonical_symbol8_DFA12184.source_only_boundary.v1",status:"SOURCE_ONLY_ALL_CURRENT_IMPORTS_BOUND_TARGET_UNCOMPILED",source_commit:c.source_commit,source:clone(c.source),module:c.module,source_unchanged:true,source_API_distinct_records:true,source_API_roles_alias_one_exact_Root_record:false,accepted_dependencies:16,target_closure:17,protected_paths:44,payload_locators:44,compile_protections:45,official_protections:67,ordered_endpoints:clone(c.endpoints),source_API_checks_adopted_without_replay:true,canonical_DFA_source_API_bound:true,canonical_DFA_actual_acceptance:false,Closed_Safe_labeling:false,P196:"UNRESOLVED",actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,compiler_calls:0,kernel_calls:0,source_body_calls:0,finite_predicate_calls:0,constructor_calls:0,search_calls:0,original_calls:0,observer_calls:0,decoder_calls:0,archive_calls:0,workflow_activations:0,ref_calls:0,full_kernel_acceptance:false,execution_authorized:false,activation_owner:"Root",unrelated_closed_scopes_preserved:true,source_API_historical_flags_preserved:true,current_dependency_inventory_separate:true,genuine_extra_FULL_reviews:clone(r.binding.extra_FULL_reviews)};
 json("source_only_boundary.json",boundary);
 json("metadata/current_api_publication_binding.json",{schema:"p196.canonical_DFA12184.current_api_publication_binding.v1",status:"EXACT_CURRENT_SOURCE_API_AND_IMPORT_FULL_PUBLICATIONS_BOUND",current_publication:clone(r.binding.current_publication),independent_source_API:clone(c.source_API),Root_source_API:clone(c.Root_source_API),current_FULL_dependencies:clone(r.binding.extra_FULL_reviews),historical_pending_source_API_fields_unchanged:true,old_mathematical_checks_replayed:0,all_subject_calls:0});
 const compatibility={schema:"p196.canonical_DFA12184.current_consumed_contracts.v1",source_manifest_schema:"p196-batch31-symbol-eight-parity-dfa-0001-first-compile-source-manifest-v1",accepted_import_receipt_schema:r.inputs.accepted_imports.schema,inherited_schema_strings_are_strict_consumed_contracts:true,current_peer_schema:c.source_API.schema,current_Root_schema:c.Root_source_API.schema,current_peer_status:c.source_API.status,current_Root_status:c.Root_source_API.status,current_requirements_status:c.proposed_strict_restoration_status,current_source_API_selectors:clone(r.contracts.source_api.required_fields),current_Root_API_selectors:clone(r.contracts.Root_source_api.required_selectors||r.contracts.Root_source_api.required_fields),current_extra_FULL_contracts:clone(r.contracts.accepted_extra_imports),strict_direct_imports:clone(c.direct_imports),operative_import_pair_paths:32,operative_restoration_paths:44,parent_inventory_commit_key:"commit",parent_source_files:22,parent_source_prefix:c.source_prefix,source_proof_unchanged:true,current_source_commit:c.source_commit,old_subject_calls:0,helper_bytes_unchanged:true,wrapper_bound_TIMEOUTS:{official_kernel_replay:120,imported_axiom_audit:60}};
 json("metadata/compatibility_contracts.json",compatibility);
 const dispatch=clone(d.dispatch);dispatch.schema="p196.canonical_DFA12184.named_dispatch_fields.v1";
 for(const row of dispatch.bindings){
   if(row.path==="source_manifest.json"){row.identity=null;row.binding="RUNTIME_HASH_OF_CURRENT_MANIFEST_SELF_HASH_EXCLUDED";}
   else {if(!f[row.path])throw Error("Missing dispatch input "+row.path);row.identity=clone(f[row.path].pin);}
 }
 json("metadata/named_dispatch_fields.json",dispatch);
 const activation={schema:"p196.canonical_DFA12184.activation_dispatch_contract.v1",status:"INERT_REQUIRES_CURRENT_INDEPENDENT_OPERATIONS_AND_DECODER_ACCEPTANCE",repository:"taco-jpg/p196-algorithm",package:c.package,branch:c.branch,workflow_path:c.workflow_path,workflow_draft:desc("workflow.yml.draft"),source_commit:c.source_commit,source:clone(c.source),required_review_status:plan.required_review_status,required_decoder_status:plan.required_decoder_status,dispatch_schema:plan.dispatch_schema,mode:plan.dispatch_mode,bindings:clone(dispatch.bindings),field_count:dispatch.bindings.length,expected_parent_rule:"The one actual candidate has the reviewed operations publication as its sole parent; independent review exposes reviewed_commit at top level and dispatch.expected_parent equals it.",independent_review_path:"independent_hosted_review.json",actual_dispatch:null,actual_source_commit:null,actual_run_id:null,actual_job_id:null,activation_owner:"Root",activation_authorized:false,publication_does_not_activate:true,ref_mutations:0,review_gate_does_not_imply_actual_proof:true};
 json("activation_dispatch_contract.json",activation);
 r.programs=programs;r.derivations=derived;r.plan=plan;r.plan_field_files=mapping;r.compile_contract=cc;r.protocol=protocols;r.projection=projection;r.dispatch=dispatch;r.scope=scope;r.boundary=boundary;r.compatibility=compatibility;r.phase="ALL_CURRENT_CONTROLS_MATERIALIZED_UNREVIEWED";
 return r;
};