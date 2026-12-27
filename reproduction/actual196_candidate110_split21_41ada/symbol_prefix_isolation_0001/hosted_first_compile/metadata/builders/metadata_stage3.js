function buildMetadataStage3(input,h) {
 const {cfg,dc,mappings,donor,peer,root}=input,F=input.files,state=input.state;
 const helpers=new Function(input.helperRaw+";return {baseRenameValue,replaceProgramLiteral};")();
 const V=v=>helpers.baseRenameValue(v,mappings),get=p=>V(JSON.parse(dc[p].raw));
 const json=(p,v)=>{const raw=JSON.stringify(v,null,2)+"\n";F[p]={raw,value:v,pin:h.pinText(raw),origin:"NEW_CURRENT_METADATA"};return F[p];};
 const desc=p=>({path:p,...F[p].pin});
 function exactRaw(path,r){F[path]={raw:r.raw,pin:r.pin,value:r.value,origin:"EXACT_ACCEPTED_DONOR_PEER"};}
 exactRaw("reference/accepted_NN22_operations_peer.json",input.donorPeer);
 exactRaw("reference/accepted_NN22_decoder_peer.json",input.donorDecoder);
 const sourceAPI={commit:cfg.peer.commit,record:{bytes:cfg.peer.bytes,sha256:cfg.peer.sha256,git_blob:cfg.peer.git_blob},readback_commit:"8e785e54fb2ba6f5e5c3e50eaa0136046179bacd"};
 const RootAPI={commit:cfg.Root_API.commit,record:{bytes:cfg.Root_API.bytes,sha256:cfg.Root_API.sha256,git_blob:cfg.Root_API.git_blob}};
 const source={module:cfg.module,namespace:cfg.namespace,short_name:cfg.name,source_commit:cfg.source_commit,source_prefix:cfg.source_prefix,source:cfg.source,endpoints:cfg.endpoints};
 const acceptedDonor={commit:donor.commit,source:dc["owned_decoder/decode_owned_original.js"].pin,
 source_review:desc("reference/accepted_NN22_decoder_peer.json"),source_review_commit:donor.accepted_operations_peer,
 operations_review:desc("reference/accepted_NN22_operations_peer.json"),accepted_checks_replayed:0};
 let v=get("owned_decoder/binding_contract.json");
 Object.assign(v,{function_name:cfg.decoder_function,decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),protocol:cfg.protocol,accepted_donor:acceptedDonor,
 scope:{module:cfg.module,source:cfg.source,endpoint_count:4,endpoints:cfg.endpoints,accepted_dependencies:13,prospective_target_closure:14,pending_FULL_dependencies:0}});
 json("owned_decoder/binding_contract.json",v);
 v=get("owned_decoder/role_projection.json");Object.assign(v,{producer:desc("print_retained_diagnostics.py"),decoder:desc("owned_decoder/decode_owned_original.js"),protocol:cfg.protocol});json("owned_decoder/role_projection.json",v);
 v=get("stdout_export_contract.json");Object.assign(v,{producer:desc("print_retained_diagnostics.py"),source_stages:{target_compiler:1,same_object_kernel:1,fresh_imported_axiom_invocation:1,endpoint_count:4},source:{module:cfg.module,...cfg.source},endpoint_count:4,endpoints:cfg.endpoints,protocol:cfg.protocol});json("stdout_export_contract.json",v);
 v=get("original_intake_contract.json");Object.assign(v,{decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),protocol:cfg.protocol,source:cfg.source,endpoint_count:4,endpoints:cfg.endpoints});
 v.sequence=v.sequence.map(s=>s.replaceAll("three-endpoint","four-endpoint"));json("original_intake_contract.json",v);
 v=get("scope_and_acceptance_contract.json");Object.assign(v,{source:cfg.source,source_commit:cfg.source_commit,source_API:sourceAPI,Root_source_API:RootAPI,endpoints:cfg.endpoints,endpoint_count:4,planned_fresh_endpoint_count:4,compiler_timeout_seconds:60,official_timeout_per_step:60,scheduled_proof_stage_budget_seconds:180,
 mathematical_scope:"The unchanged source adds two states per arbitrary-symbol lift, preserves the full Word language by projection, and isolates the chosen one-symbol prefix. Its final theorem composes lifts for7 and15 under the same supplied original Closed/Safe/seed invariant. It does not construct that invariant, preserve a fixed21-state budget, or claim P196 is resolved.",
 known_source_correction:"The accepted source includes explicit DFA.run_cons and if_pos rfl for the arbitrary-symbol case. Operations make no source or proof-body edit."});
 v.required_gates=v.required_gates.map(s=>s.replaceAll("three-endpoint","four-endpoint"));json("scope_and_acceptance_contract.json",v);
 const index=F["checkout_payload_index.json"].value;
 v=get("source_only_boundary.json");Object.assign(v,{source,source_API:sourceAPI,Root_source_API:RootAPI,checkout_bytes:index.total_payload_bytes,ordered_endpoint_count:4,first_compile_timeout_seconds:60,official_timeout_per_step:60,scheduled_proof_stage_budget_seconds:180});json("source_only_boundary.json",v);
 let plan=get("plan.json");
 Object.assign(plan,{endpoint_count:4,endpoints:cfg.endpoints,source_sha256:cfg.source.sha256,source_git_blob:cfg.source.git_blob,source_bytes:cfg.source.bytes,compile_preparation_commit:cfg.source_commit,parent_source_prefix:cfg.source_prefix,parent_source_files:10,parent_source_inventory_sha256:F["history/parent_source_inventory.json"].pin.sha256,
 checkout_payload_bytes:index.total_payload_bytes,checkout_payload_tree:index.git_tree,source_api_review_commit:cfg.peer.commit,source_api_review_sha256:cfg.peer.sha256,source_preparation_review_sha256:cfg.peer.sha256,
 source_Root_API_adoption_sha256:cfg.Root_API.sha256,Root_source_API_commit:cfg.Root_API.commit,Root_source_api_review_sha256:cfg.Root_API.sha256,
 required_review_status:cfg.required_operations_status,required_compile_status:cfg.required_compile_status,required_decoder_status:cfg.required_decoder_status,
 planned_fresh_endpoint_count:4,first_timeout_seconds:60,official_timeout_per_step:60,target_axiom_print_commands:4,
 scheduled_proof_stage_budget_seconds:180,per_attempt_maximum_seconds:300,compile_child_outer_timeout_seconds:120,official_child_outer_timeout_seconds:180,
 fresh_imported_audit_query:"import "+cfg.module+"\n"+cfg.endpoints.map(ep=>"#print axioms "+ep+"\n").join(""),
 donor_operations:{commit:donor.commit,prefix:donor.prefix,source_manifest:dc["source_manifest.json"].pin,operations_peer_commit:donor.accepted_operations_peer,operations_peer:input.donorPeer.pin,decoder_peer:input.donorDecoder.pin,accepted_programs_not_executed:true,accepted_checks_replayed:0},
 owned_stdout_decoder:{...desc("owned_decoder/decode_owned_original.js"),function_name:cfg.decoder_function},
 stdout_diagnostic:{...plan.stdout_diagnostic,schema:cfg.protocol,sha256:F["print_retained_diagnostics.py"].pin.sha256}});
 plan.compiler_command=plan.compiler_command.map(x=>x==="600"?"60":x);
 const fieldPaths={
 restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",requirements_sha256:"requirements.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",workflow_sha256:"workflow.yml.draft",dependency_guard_sha256:"require_actual_dependencies.py",compile_contract_sha256:"compile_source/first_compile_contract.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",inventory_sha256:"compile_source/harness/import_inventory.json",accepted_import_receipt_sha256:"accepted_imports.json",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",official_wrapper_sha256:"official/run_same_object.py",official_helper_sha256:"official/replay_owned_module.py",stdout_producer_sha256:"print_retained_diagnostics.py",owned_decoder_source_sha256:"owned_decoder/decode_owned_original.js",owned_decoder_contract_sha256:"owned_decoder/binding_contract.json",expected_official_protection_shape_sha256:"expected_official_protection_shape.json",accepted_native_cnf_verification_sha256:"reference/native_cnf_verification.json",accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",stdout_export_contract_sha256:"stdout_export_contract.json",first_attempt_budget_sha256:"metadata/first_attempt_budget.json"};
 for(const [key,path]of Object.entries(fieldPaths)){if(!F[path])throw Error("Missing plan path "+path);plan[key]=F[path].pin.sha256;}
 plan.compile_source_files=plan.compile_source_files.map(row=>({path:row.path,...F["compile_source/"+row.path].pin}));
 json("plan.json",plan);
 helpers.replaceProgramLiteral(state,"run_first_compile.py",dc["plan.json"].pin.sha256,F["plan.json"].pin.sha256,1);
 F["run_first_compile.py"]={raw:state.programs["run_first_compile.py"],pin:h.pinText(state.programs["run_first_compile.py"]),origin:"EXACT_SOURCE_DERIVATIVE"};
 v=get("activation_dispatch_contract.json");
 for(const row of v.bindings){if(row.path==="source_manifest.json"){row.identity=null;row.binding="RUNTIME_HASH_OF_CURRENT_MANIFEST_SELF_HASH_EXCLUDED";}else{if(!F[row.path])throw Error("Missing dispatch path "+row.path);row.identity=F[row.path].pin;}}
 json("activation_dispatch_contract.json",v);
 let named=get("metadata/named_dispatch_fields.json"),raw=state.programs["run_first_compile.py"];
 const start=raw.indexOf("    bindings = {"),end=raw.indexOf("\n    }",start)+6;
 if(start<0||end<start)throw Error("Cannot locate current named dispatch source span");
 Object.assign(named,{source_sha256:F["run_first_compile.py"].pin.sha256,source_bytes:F["run_first_compile.py"].pin.bytes,span_start:start,span_end:end,span:h.pinText(raw.slice(start,end))});
 json("metadata/named_dispatch_fields.json",named);
 return {files:F,state,sourceAPI,RootAPI,source,acceptedDonor,plan_field_paths:fieldPaths};
}