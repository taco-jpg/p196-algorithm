function bindNextEightRuntime(input,out,core,H){
 const need=(v,m)=>{if(!v)throw Error(m);},json=v=>JSON.stringify(v,null,2)+"\n",clone=v=>JSON.parse(JSON.stringify(v)),coreSha=core.sha,files={},old=clone(out.contract);
 need(coreSha==="a29933ff421ee4ba7b4a0bf741cd5237b72789d8"&&core.tree.sha==="db4a672032a09ef5564178fe81385cdaa67f572e"&&core.parents.length===1&&core.parents[0].sha===input.data_binding,"actual source identity");
 const requirements=[
 "Inspect all five changed whole controller blocks, all58 reversible frames,48 current roles and the complete NativeGate methods.",
 "Preserve the literal strict compile/replay/imported full-type and axiom-audit stage and every process, memory, timeout, thread and failure-collection guard.",
 "Preserve the exact legacy6/111,91,received3,existing4 and received6 restoration pipeline through verified104/208; retain all earlier source/object/import pairs.",
 "Validate the six newly received history providers against their complete original95/104 contexts and compare only their selected direct imports to the current restored closure; require complete110/220.",
 "Validate the retained94/188 subset certificate before calling the literal accepted174 git1 installer. Its local95 result adds exactly one provider; merge that row into110 to obtain111/222.",
 "Validate all three existing-history routes after111, including the original TenNineOne stage receipts, Prefix key and trace, and Physical producer receipt fields; require complete114/228.",
 "Inspect complete acceptance records, original receipt/member schemas, full types, canonical accepted-key or explicit null identities, and exact transport pins. No Foundation object substitution or accepted proof replay is permitted.",
 "Preserve the literal received-original validator and the exact fixed plans and byte caps. Distinguish added source/object files12,2,6 from complete context files220,222,228.",
 "Check346 exact cache addresses from57 actual API origins and36 opaque leaves, the derived current-prefix guard, and the externally bound actual DATA snapshot. Do not reintroduce historical commit fetches or original endpoints.",
 "Bind all8 exact source/audit/current-genuine packets and11 full public types. Accept only each target's explicitly pinned report schema and count/type representation; reject every inconsistent declared origin or Git alias.",
 "Preserve the exact current v0 print-only supplement90d: current81fc source equals sealed-intake81fc, while oldeddb differs by the exact290-byte two-command suffix; original audit authority is unchanged.",
 "Keep the fixed8/full11/24-stage,114-provider/122-node closure. Accepted174 is included through the explicit retained94 subset; unused SevenSixEleven remains outside this closure.",
 "Require actual Root and distinct independent current controls bound to this source commit and all48 roles. The five scope freeze fields remain inactive or null until Root freezes an actual integrated lineage.",
 "Preserve original authority and closed original terminal/parser/archive latches. Current author checks and prior source/control reviews are separately attributed and do not imply native acceptance.",
 "Inspect the full forward and inverse code delta, all23 literal top-level blocks and the literal NativeGate.stage body, together with the complete saved pure-JavaScript reproduction inputs."
 ];
 const current={...old,reviewed_commit:coreSha,source_identity_binding_pending:false,review_requirements:requirements};
 const before=json(old),after=json(current),arrayBlock=a=>JSON.stringify(a,null,2).split("\n").map((s,i)=>i?"  "+s:s).join("\n");
 const frames=[
 {field:"reviewed_commit",before:'"reviewed_commit": null,',after:'"reviewed_commit": "'+coreSha+'",',count:1},
 {field:"source_identity_binding_pending",before:'"source_identity_binding_pending": true,',after:'"source_identity_binding_pending": false,',count:1},
 {field:"review_requirements",before:'  "review_requirements": '+arrayBlock(old.review_requirements)+",",after:'  "review_requirements": '+arrayBlock(requirements)+",",count:1}
 ];
 let forward=before;for(const f of frames){need(forward.split(f.before).length-1===1,"unique forward "+f.field);forward=forward.replace(f.before,f.after);}need(forward===after,"complete contract forward");
 let inverse=after;for(const f of [...frames].reverse()){need(inverse.split(f.after).length-1===1,"unique inverse "+f.field);inverse=inverse.replace(f.after,f.before);}need(inverse===before,"complete contract inverse");
 files["CONTROL_REVIEW_CONTRACT.json"]=after;
 files["READINESS.json"]=json({
 schema:"p196-next-eight-union114-readiness-v1",status:"PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING",reviewed_source_commit:coreSha,
 source_tree:core.tree.sha,actual_data_core:input.data_core,actual_data_binding:input.data_binding,restoration_core:input.restoration_core,source_intake_final:input.source_intake_final,
 new_module_count:8,new_endpoint_count:11,new_native_stages:24,old_module_count:114,dag_node_count:122,role_count:48,frame_count:58,
 exact_source_audit_pairs_preserved:true,all_current_source_api_reviews_bound:true,accepted_proof_replays:0,
 restoration:{base104_ready:true,received_history6_ready:true,accepted174_ready:true,retained94_certificate_required:true,existing_history3_ready:true,complete_provider_count:114,complete_source_object_files:228},
 transport:{address_count:346,origin_count:57,opaque_count:36,original_requests:0,historical_git_fetches:0,cache_prefix_coupled:true},
 current_root_control:null,current_independent_control:null,activation_base:null,source_scope_commit:null,scope_status:"PREPARED_INACTIVE",
 pending:["Actual Root current control","Actual distinct independent current control","Root integration onto the actual owned inactive lineage","Root-only five-field freeze and activation"],
 original_custody:"Original archives, producing terminals and saved parsers retain their closed historical latches; this preparation performs no acquisition or parsing.",
 execution_status:"No Python syntax, Lean elaboration, native stage, original parser or workflow execution is claimed."
 });
 const phases=[
 {name:"retained91",program:"restore_union91.py",input_provider_count:6,complete_provider_count:91,complete_source_object_files:182,literal_baseline:true},
 {name:"retained_received3",program:"restore_received_git3.py",plan:"EXTRA_PROVIDER_RESTORATION_PLAN.json",input_provider_count:91,added_provider_count:3,added_source_object_files:6,complete_provider_count:94,complete_source_object_files:188,literal_baseline:true},
 {name:"retained_existing4",program:"restore_existing_git4.py",plan:"EXTRA_EXISTING_GIT4_PLAN.json",input_provider_count:94,added_provider_count:4,added_source_object_files:8,complete_provider_count:98,complete_source_object_files:196,literal_baseline:true},
 {name:"retained_received6",program:"restore_received_git6.py",plan:"EXTRA_RECEIVED_GIT6_PLAN.json",input_provider_count:98,added_provider_count:6,added_source_object_files:12,complete_provider_count:104,complete_source_object_files:208,literal_baseline:true},
 {name:"received_history6",program:"restore_received_history6.py",plan:"EXTRA_RECEIVED_HISTORY6_PLAN.json",input_provider_count:104,added_provider_count:6,added_source_object_files:12,complete_provider_count:110,complete_source_object_files:220,source_core:input.restoration_core},
 {name:"accepted174",program:"restore_received_git1.py",plan:"EXTRA_RECEIVED_GIT1_PLAN.json",input_complete_provider_count:110,local_input_provider_count:94,local_input_source_object_files:188,local_result_provider_count:95,added_provider_count:1,added_source_object_files:2,complete_provider_count:111,complete_source_object_files:222,literal_existing_installer:true,retained94_subset_certificate_required:true},
 {name:"existing_history3",program:"restore_existing_history3.py",plan:"EXTRA_EXISTING_HISTORY3_PLAN.json",input_provider_count:111,added_provider_count:3,added_source_object_files:6,complete_provider_count:114,complete_source_object_files:228,source_core:input.restoration_core}
 ];
 files["RESTORATION_CONTRACT.json"]=json({schema:"p196-next-eight-union114-restoration-contract-v1",reviewed_source_commit:coreSha,phases,
 program_pins:Object.fromEntries([...new Set(phases.map(p=>p.program))].map(n=>[n,H(out.files[n])])),
 plan_pins:Object.fromEntries(phases.filter(p=>p.plan).map(p=>[p.plan,H(out.files[p.plan])])),
 all_original_source_object_import_identities_preserved:true,selected_direct_import_comparison:true,original_historical_contexts_preserved:true,
 prefix_original_key_and_trace_preserved:true,physical_original_inventory_count:47,physical_portable_inventory_count:43,physical_foundation_report_exclusions:4,
 no_foundation_substitution:true,original_requests:0,accepted_proof_processes:0,native_processes:0,ref_mutations:0,
 qualifications:["Prefix's original acceptance-report path is authenticated but its complete report body was not newly acquired; the saved qualified projection and original key/trace authority remain explicit.","Opaque archive/object and saved-log blobs were linked by immutable Git identity, without body reads.","Physical stage receipts use their actual producer command/returncode/limits schema; no synthetic status/module fields are required."]});
 files["RESTORATION_DELTA.json"]=json({schema:"p196-next-eight-restoration-integration-delta-v1",
 baseline:{commit:input.controller.commit,prefix:input.baseline_prefix,complete_provider_count:104,complete_source_object_files:208},
 current:{commit:coreSha,complete_provider_count:114,complete_source_object_files:228},
 retained_programs:["original_provider.py","restore_original_members.py","restore_union91.py","restore_received_git3.py","restore_existing_git4.py","restore_received_git6.py","validate_received_originals.py"],
 added_phases:phases.slice(4),exact_controller_frames:"CONTROL_DELTA.json",whole_function_bindings:"FUNCTION_BINDINGS.json",
 source_restoration_core:input.restoration_core,controller_integration_is_new:true,prior_restoration_only_reviews_are_not_whole_controller_approval:true,proof_resource_changes:[],
 original_or_payload_operations:0});
 files["CHECKPOINT.md"]=[
 "# Eight history modules over114 accepted providers","",
 "Current executable source: "+coreSha+"; DATA "+input.data_core+" and actual DATA binding "+input.data_binding+".","",
 "Selection is fixed at8 modules,11 complete public endpoints,24 native stages,114 import-only accepted providers and122 DAG nodes. Source/audit/current genuine authority is carried byte-for-byte. Future width and complementary new research remain outside this batch.","",
 "The literal91→94→98→104 restoration prefix is extended through received history6 to110, literal accepted174 on a verified retained94 subset and one-row merge to111, then exact existing3 to114. Added file counts12/2/6 are distinct from complete context counts220/222/228. No accepted module is rebuilt or replayed.","",
 "Current runtime has58 reversible frames and48 review roles. All23 unchanged top-level blocks and the strict NativeGate.stage body remain literal. Proof memory, time, thread, replay, audit and failure-collection guards are unchanged. The exact-origin reader binds346 addresses/57 origins/36 opaque entries and derives its manifest prefix from the current cache prefix.","",
 "R134 identified stale inherited review instructions in the early core contract. The documentary binding changes only reviewed_commit, source_identity_binding_pending and review_requirements, with full byte inverses. All current numeric fields, roles, programs, source/audit pairs, scope and DATA remain unchanged. Required top-level control documents are supplied here before activation.","",
 "The v0 supplement compares current81fc with the already-current source intake81fc. Oldeddb proof text is preserved as the first22167 bytes plus the exact290-byte two-print suffix; its original audit authority is unchanged.","",
 "Current author/static and metadata-model results are separate from prior DATA/restoration findings and both pending independent current controls. No Python/Lean/native/original endpoint/parser/archive/object-body/ref operation was performed by this preparation. Root retains execution and original custody.",""
 ].join("\n");
 files["runtime_binding/BINDING_DELTA.json"]=json({schema:"p196-next-eight-runtime-documentary-binding-delta-v1",source_commit:coreSha,source_tree:core.tree.sha,source_parent:core.parents[0].sha,frames,before:H(before),after:H(after),whole_forward:true,whole_inverse:true,changed_contract_fields:frames.map(f=>f.field),runtime_scope_roles_sources_audits_cache_unchanged:true,reviewer_finding:{reviewer:"R134 / verification_access",finding:"Early core review_requirements retained prior51/34/254/31/27/5/full8/15/104/109 and excluded174 wording. Current numeric fields and48 roles were already correct.",correction:"Current requirements describe58/48/346/57/36/8/full11/24/114/122 and included174; no runtime/data correction."}});
 files["runtime_binding/CURRENT_SOURCE_BINDING.json"]=json({schema:"p196-next-eight-current-source-binding-v1",reviewed_commit:coreSha,source_tree:core.tree.sha,source_parent:core.parents[0].sha,contract:H(after),role_count:48,programs:Object.fromEntries(["prepare_next_history_gate.py","git_origin_cache.py","research-serotine95-next-history.yml.txt"].map(n=>[n,H(out.files[n])])),scope:H(out.files["scope.json"]),source_audit_current_review_files:Object.fromEntries(Object.entries(out.files).filter(([n])=>n.startsWith("sources/")||n.startsWith("source-reviews/")).map(([n,t])=>[n,H(t)])),current_control_approvals:null,activation:null,native_acceptance:false});
 return {files,contract:current,frames,before_contract:before,after_contract:after,phases};
}
