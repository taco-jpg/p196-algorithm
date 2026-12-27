function packageFive95Runtime(I,O,H,check){
 const json=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),files={...O.files};
 const checks=check(I,O,H);if(checks.checks_failed)throw Error("current runtime checks");
 const roles=Object.fromEntries(Object.entries(O.roles).map(([role,p])=>[role,{path:I.prefix+"/"+p,...H(files[p])}]));
 const old=I.baseline_control_contract.obj;
 const contract={schema:"p196-five-source-union95-review-contract-v1",required_report_schema:"p196-five-source-union95-control-review-v1",
 required_status:"CONTROL_SOURCE_PASS_NATIVE_PENDING",reviewed_commit:null,source_identity_binding_pending:true,
 new_module_count:5,new_endpoint_count:5,old_module_count:95,new_native_stages:15,legacy_module_count:6,legacy_graft_count:111,
 target_descriptor_sha256:O.target_descriptor_sha256,
 required_literals:{...old.required_literals,base94_restoration_preserved:true,received_git1_ready:true,literal_received_validator_preserved:true,accepted174_excluded_from_new_targets:true},
 required_positive_fields:["checks_passed"],required_nonempty_fields:["reviewer"],roles,freeze_fields:clone(old.freeze_fields),
 controls_required:2,distinct_reviewer_strings_required:true,current_approval:false,source_preparation_origin:I.source_intake_final,
 actual_data_snapshot:I.actual_data_metadata.sha,actual_data_binding:I.actual_data_final_metadata.sha,actual_received174_descriptor:I.receiver_custody.descriptor,
 inactive_receiving_parent:null,future_activation_base:null,
 review_requirements:[
 "Inspect all five changed top-level controller blocks, including NativeGate, and every complete reversible global/workflow frame.",
 "Preserve the exact old94 restoration: original6/111, base91 and received git3. No accepted provider build or replay.",
 "Pass VERIFIED94/188 with actual pair-pin providers to git1, append only accepted174, and require95/190 before native work.",
 "Validate the actual v2 descriptor, CASE, complete original acceptance/type/stage/context bindings and PLAN_PIN-only installer delta.",
 "Bind all193 cache addresses,34 actual original API commits,18 opaque leaves by metadata, and the derived preparation-prefix guard.",
 "Preserve all five complete source/audit/genuine identities, all original audit authorities and the four untouched source/review pairs.",
 "Verify the five full endpoints and100-node DAG. Accepted174 is exclusively an old provider.",
 "Keep NativeGate.stage, official same-object replay, axiom checks, resource limits, token permissions and failure preservation literal.",
 "Require fresh distinct current Root and independent controls. Historical draft229 and prior reviews are not current approvals.",
 "Keep activation_base and control identities null until Root performs the final actual-lineage freeze."],
 author_disclosure:"R134 authors this runtime and git1 installer. The validator is literal Incoming receiver code. R134 source authorship and review participation remain disclosed in each underlying genuine source report. This author packet is not independent runtime approval."};
 files["CONTROL_REVIEW_CONTRACT.json"]=json(contract);
 files["CONTROL_DELTA.json"]=json({schema:"p196-five95-runtime-control-delta-v1",baseline:I.baseline_origin,current_source_commit:null,frames:O.frames,full_inverse_exact:true,
 changed_top_level_blocks:5,literal_top_level_blocks:23,changed_class_methods:["__init__","execute"],literal_strict_stage:true,
 current_received174_plan_pin:H(files["EXTRA_RECEIVED_GIT1_PLAN.json"]),qualification:"Ready193-address/95-provider construction. The unarmed historical draft additionally changed RECOVERY_INPUTS_READY toFalse."});
 files["FUNCTION_BINDINGS.json"]=json({schema:"p196-five95-runtime-function-bindings-v1",top_level_blocks:O.function_bindings,native_methods:O.method_bindings,
 strict_stage_literal:true,changed_top_level:5,unchanged_top_level:23,changed_methods:2,unchanged_methods:5});
 files["AUTHOR_CHECKS.json"]=json(checks);
 files["READINESS.json"]=json({schema:"p196-five95-runtime-readiness-v1",status:"COMPLETE_EXECUTABLE_PREPARED_INACTIVE",reviewed_source_commit:null,
 source_identity_binding_pending:true,source_intake_final:I.source_intake_final,actual_data_snapshot:I.actual_data_metadata.sha,actual_data_binding:I.actual_data_final_metadata.sha,
 received174_descriptor:I.receiver_custody.descriptor,counts:{modules:5,full_endpoints:5,native_stages:15,old_providers:95,source_object_files:190,project_nodes:100,cache_addresses:193,original_API_origins:34,opaque_leaves:18},
 activation_base:null,root_control_review:null,independent_control_review:null,prior_controls_historical_only:true,native_restoration:"PENDING",
 old_proof_replays:0,original_requests:0,opaque_payload_reads:0,native_processes:0,ref_mutations:0});
 files["RESTORATION_CONTRACT.json"]=json({schema:"p196-five95-restoration-contract-v1",
 stages:[{name:"literal_union91",module:"restore_union91.py",result:"VERIFIED",providers:91,source_object_files:182},
 {name:"literal_received_git3",module:"restore_received_git3.py",result:"VERIFIED_RECEIVED_GIT3_DATA_ONLY",base_providers:91,extra_providers:3,extra_files:6,complete_providers:94,complete_files:188},
 {name:"received_git1",module:"restore_received_git1.py",result:"VERIFIED_RECEIVED_GIT1_DATA_ONLY",base_providers:94,base_files:188,extra_providers:1,extra_files:2,complete_providers:95,complete_files:190}],
 interface:"restore(here, context, evidence, cache, base_result)",result_file:"EXTRA_RECEIVED_GIT1_RESULT.json",
 required_new_base_result:{status:"VERIFIED",provider_count:94,source_object_files:188,providers:"All old94 pair-pin source/object records and imports, derived from actual restored files.",original_artifact_requests:0,accepted_proof_processes:0,native_processes:0,ref_mutations:0},
 original_validator_pin:H(files["validate_received_originals.py"]),received_case_pin:H(files["RECEIVED174_ORIGINAL_CASE.json"]),
 plan_pin:H(files["EXTRA_RECEIVED_GIT1_PLAN.json"]),installer_pin:H(files["restore_received_git1.py"]),actual_descriptor:I.receiver_custody.descriptor,
 all94_source_object_rows_preserved:true,strict_native_stage_unchanged:true,original_endpoint_requests:0,old_builds:0,old_replays:0,canonical_keys_created:0,trace_files_created:0,
 object_cap_bytes:4194304,metadata_cap_bytes:1048576,aggregate_member_cap_bytes:8388608,native_memory_limit_bytes:8589934592,native_wall_seconds:1200});
 files["RESTORATION_DELTA.json"]=json({schema:"p196-five95-restoration-delta-v1",base94_union_pin:H(files["PROVIDER_UNION94.json"]),complete95_union_pin:H(files["PROVIDER_UNION95.json"]),
 literal_union91_restorer:H(files["restore_union91.py"]),literal_git3_restorer:H(files["restore_received_git3.py"]),git1_ready_delta:JSON.parse(files["RECEIVED174_BINDING_DELTA.json"]),
 complete_old94_map_must_be_unchanged_after_append:true,new_provider_count:1,new_target_count:5,project_order_and_edges_literal:true,native_restoration_pending:true});
 const selected=["TARGETS.json","FULL_TYPE_INVENTORY.json","FULL_PUBLIC_TYPES.json","SOURCE_API_BINDINGS.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json",
 ...JSON.parse(files["TARGETS.json"]).targets.flatMap(t=>[t.source_path.slice(I.prefix.length+1),t.audit_path.slice(I.prefix.length+1),t.original_source_review.local_file])];
 files["SOURCE_FILE_MANIFEST.json"]=json({schema:"p196-five95-current-source-file-manifest-v1",actual_parent:I.actual_data_final_metadata.sha,source_preparation_commit:I.source_intake_commit,
 prefix:I.prefix,files:Object.fromEntries(selected.map(p=>[p,H(files[p])])),actual_source_authority_retained:true,source_edit_by_assembler:false});
 files["CHECKPOINT.md"]="# Fixed FIVE95 executable preparation\n\nFive remaining modules and their five full imported audits are selected. The measured10813 repair has its current genuine report; the other four source/review authorities and all audit authorities remain exact.\n\nThe controller restores the original94 providers and the pinned accepted174 pair, requiring95/190 before and throughout15 new native stages. Accepted174 is excluded from the new target list. No accepted proof replay or original artifact acquisition occurs in this gate.\n\nThe actual received174 descriptor and193-address snapshot are bound. Root and independent current controls, source identity and activation base remain unbound in this source core. No workflow is armed. The strict stage body, resource limits and failure preservation remain literal from the SIX baseline.\n";
 for(const p of O.control_files)if(typeof files[p]!=="string")throw Error("missing control file "+p);
 for(const p of O.executable_input_files)if(typeof files[p]!=="string")throw Error("missing executable input "+p);
 for(const [name,pin]of Object.entries(O.input_pins))if(H(files[name]).sha256!==pin.sha256)throw Error("changed pinned runtime input "+name);
 return {files,contract,checks,roles,qualification:"Author packaging only. Current independent controls and native restoration remain pending."};
}
