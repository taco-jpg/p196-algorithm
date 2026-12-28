function bindSinkTransport(K){
 const H=eval(load("rootHashModuleCode")+";({describe})"),S=load(K+"_package_work"),C=S.configuration;
 const clone=x=>JSON.parse(JSON.stringify(x)),D=load(K+"_json:donor/metadata/preparation_configuration.json");
 function put(p,v){const raw=typeof v==="string"?v:JSON.stringify(v,null,2)+"\n";S.texts[p]=raw;S.pins[p]=H.describe(raw);if(typeof v!=="string")S.json[p]=v;return S.pins[p];}
 function scope(v){return JSON.parse(JSON.stringify(v).split("sparse_certificate0001").join("sparse_safety_sink0001").split("sparse-certificate-adapter-0001").join("sparse-safety-sink-0001").split("sparse_certificate_adapter_0001").join("sparse_safety_sink_0001").split("SparseCertificate0001").join("SparseSafetySink0001").split("compile-sparse-adapter").join(C.job));}
 function desc(path){return{path:C.prefix+"/"+path,...S.pins[path]};}
 const tp=scope(load(K+"_json:donor/transport/transport_plan.json"));
 Object.assign(tp,{status:"FROZEN_TRANSPORT_SOURCE_GENUINE_DEPENDENCY_FULL_BOUND",
 producer:desc("transport/emit_owned_directory.py"),decoder:desc("transport/decode_owned_directory.js"),coordinator:desc("run_first_compile.py"),compile_plan:desc("plan.json"),import_inventory:desc("import_inventory.json"),Root_source_API:desc("reference/Root_source_API_review.json"),partial_import_adoption:desc("reference/Root_partial_import_adoption.json"),dependency_gate:desc("dependency_gate.json"),current_context_FULL:desc("reference/current_actual196_context_FULL.json"),current_sparse_FULL:desc("reference/accepted_sparse_FULL.json"),current_context_FULL_commit:C.current_actual196_context_FULL.commit,current_sparse_FULL_commit:C.sparse_FULL.commit,accepted_context_authority_commit:D.partial_import_adoption.commit,source_API_authority_commit:C.Root_source_API.commit,expected_output_paths:C.expected_output_paths});
 put("transport/transport_plan.json",tp);
 let raw=S.programs.raws["workflow.yml.draft"],a=load(K+"_pin:donor/transport/transport_plan.json").sha256,b=S.pins["transport/transport_plan.json"].sha256,n=raw.split(a).length-1;
 if(n!==1)throw Error("workflow plan binding");
 raw=raw.split(a).join(b);S.programs.records["workflow.yml.draft"].operations.push({before:a,after:b,occurrences:n});S.programs.raws["workflow.yml.draft"]=raw;S.programs.records["workflow.yml.draft"].after=H.describe(raw);put("workflow.yml.draft",raw);
 const intake=scope(load(K+"_json:donor/original_intake_contract.json"));
 Object.assign(intake,{transport_plan:S.pins["transport/transport_plan.json"],producer:S.pins["transport/emit_owned_directory.py"],decoder:S.pins["transport/decode_owned_directory.js"],current_context_FULL_commit:C.current_actual196_context_FULL.commit,current_sparse_FULL_commit:C.sparse_FULL.commit});
 intake.steps=intake.steps.map(x=>x.replace("five ordered fresh axiom prints","two ordered fresh axiom prints"));
 put("original_intake_contract.json",intake);
 const binding=scope(load(K+"_json:donor/owned_decoder/actual_binding.template.json"));
 Object.assign(binding.expected_context,{
 transport_plan_sha256:S.pins["transport/transport_plan.json"].sha256,compile_plan_sha256:S.pins["plan.json"].sha256,
 producer_sha256:S.pins["transport/emit_owned_directory.py"].sha256,decoder_sha256:S.pins["transport/decode_owned_directory.js"].sha256,
 coordinator_sha256:S.pins["run_first_compile.py"].sha256,import_inventory_sha256:S.pins["import_inventory.json"].sha256,
 Root_source_API_sha256:C.Root_source_API.sha256,partial_import_adoption_sha256:D.partial_import_adoption.sha256,
 dependency_gate_sha256:S.pins["dependency_gate.json"].sha256,current_context_FULL_sha256:C.current_actual196_context_FULL.sha256,
 current_sparse_FULL_sha256:C.sparse_FULL.sha256,accepted_context_authority_commit:D.partial_import_adoption.commit,
 source_API_authority_commit:C.Root_source_API.commit,current_context_FULL_commit:C.current_actual196_context_FULL.commit,current_sparse_FULL_commit:C.sparse_FULL.commit});
 binding.expected_output_paths=C.expected_output_paths;put("owned_decoder/actual_binding.template.json",binding);
 const compile=scope(load(K+"_json:donor/templates/Root_compile_reservation.json"));
 Object.assign(compile,{plan_sha256:S.pins["plan.json"].sha256,module:C.module,source_sha256:C.source.sha256,source_bytes:C.source.bytes,current_context_FULL_sha256:C.current_actual196_context_FULL.sha256,current_sparse_FULL_sha256:C.sparse_FULL.sha256,pending_reason:"Source/API and dependency FULL authorities are bound. Current operations/decoder acceptance and a separate Root reservation remain pending."});
 put("templates/Root_compile_reservation.json",compile);
 const transport=scope(load(K+"_json:donor/templates/Root_transport_reservation.json"));
 for(const key of ["transport_plan_sha256","compile_plan_sha256","producer_sha256","decoder_sha256","import_inventory_sha256","dependency_gate_sha256","current_context_FULL_sha256","current_sparse_FULL_sha256","accepted_context_authority_commit","source_API_authority_commit","current_context_FULL_commit","current_sparse_FULL_commit"])transport[key]=binding.expected_context[key];
 put("templates/Root_transport_reservation.json",transport);
 const dispatch=scope(load(K+"_json:donor/templates/dispatch.json"));
 Object.assign(dispatch,{plan_sha256:S.pins["plan.json"].sha256,coordinator_sha256:S.pins["run_first_compile.py"].sha256,source_sha256:C.source.sha256,transport_plan_sha256:S.pins["transport/transport_plan.json"].sha256,source_manifest_sha256:null,controls_sha256:Object.fromEntries(Object.entries(S.json["plan.json"].frozen_controls).map(([p,x])=>[p,x.sha256]))});
 put("templates/dispatch.json",dispatch);
 const mat={
 schema:"p196.sparse_safety_sink0001.first_compile.materialization_draft.v1",status:"INERT_SOURCE_ONLY_CURRENT_OPERATIONS_REVIEW_AND_ROOT_RESERVATION_PENDING",prepared_package_prefix:C.prefix,future_operations_prefix:C.prefix,planned_workflow_path:C.workflow,not_an_activation_candidate:true,execution_ready:true,execution_authorized:false,source:C.source,source_API:C.Root_source_API,independent_source_API:C.peer_source_API,source_unchanged:true,accepted_imports:23,total_closure:24,pending_full_dependency_modules:[],genuine_dependency_authorities:[C.current_actual196_context_FULL,C.sparse_FULL],
 current_frozen_controls:S.json["plan.json"].frozen_controls,
 remaining_sequence:["Independent current operations and decoder source review with exact current commit and required typed fields.","Root operations adoption and separate actual compile/transport reservation.","Materialize exactly the seven current files below on the sole frozen operations parent, with actual review pins, dispatch, reservations and the external authorization digest.","Root verifies candidate parent/tree/paths and separately owns activation."],
 candidate_paths:[C.workflow,...["dispatch.json","Root_compile_reservation.json","Root_transport_reservation.json","independent_operations_review.json","independent_decoder_source_review.json","Root_operations_adoption.json"].map(p=>C.prefix+"/"+p)],
 required_candidate_parent:"The exact operations publication commit; supplied only after this immutable packet is published.",
 authorization_values_pending:["Root_reservation_commit","candidate_controls_parent","independent_operations_record","independent_decoder_record","Root_operations_record","dispatch_sha256","compile_authorization_sha256"],
 templates_do_not_masquerade_as_acceptance:true,publication_rules:{draft_workflow_stays_outside_github_workflows:true,no_main_or_ref_write:true,no_candidate_before_real_adoption:true,pending_values_remain_null:true},
 subject_calls:0,original_calls:0,observer_calls:0,decoder_calls:0,archive_calls:0,ref_mutations:0,
 old_scope_reentry:false,P196:"UNRESOLVED",concrete_sparse_certificate_claimed:false
 };
 put("materialization_draft.json",mat);
 put("metadata/preparation_configuration.json",C);
 store(K+"_package_work",S);
 return{files:Object.keys(S.texts).length,transport:S.pins["transport/transport_plan.json"],workflow:S.pins["workflow.yml.draft"],decoder:S.pins["transport/decode_owned_directory.js"]};
}
