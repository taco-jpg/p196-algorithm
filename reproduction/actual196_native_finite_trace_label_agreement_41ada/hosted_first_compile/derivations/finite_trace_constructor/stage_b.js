function finiteTraceConstructStageB(S,H,T){
 const {clone,need,put,putj,historical,transformed,exact,numeric,textBase,derived,descriptorFields}=T;
 need(S.completed_stages.at(-1)==="A","B_follows_completed_new_metadata_stage");
 S.stage="B_CURRENT_UNINVOKED_PROGRAMS_AND_PLAN";
 const c=S.counts,op=S.old_plan;
 const numberPairs=[[9623,6464],[3928,7377],[117,c.official_protections],[95,c.compile_protections],[94,c.protected_paths],[93,c.distinct_payloads],[66,76],[33,38],[34,39]];
 const common=path=>numeric(textBase(path),numberPairs);
 let harness=common("compile_source/harness/compile_new_module.py");
 harness=exact(harness,op.accepted_import_receipt_sha256,S.accepted_pin.sha256);
 harness=exact(harness,op.execution_inputs_sha256,S.inputs_pin.sha256);
 harness=harness.replaceAll("FROZEN_33_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS","FROZEN_38_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS");
 S.harness_pin=derived("compile_source/harness/compile_new_module.py",harness);
 const contract=transformed(JSON.parse(S.R["compile_source/first_compile_contract.json"])),history={};
 for(const k of Object.keys(contract))if(/^(lookup_|pool_)/.test(k)){history[k]=contract[k];delete contract[k];}
 contract.historical_donor_full_fields=history;
 Object.assign(contract,{status:"FROZEN_REVIEWED_FINITE_TRACE_LABEL_SOURCE_ALL_IMPORTS_FULL",source_review_status:"PASS_NATIVE_FINITE_TRACE_LABEL_SOURCE_API_REVIEW",source_boundary_commit:S.source_commit,source_bytes:6464,accepted_dependencies:38,required_dependencies:38,target_closure:39,protected_paths:c.protected_paths,prospective_compile_protection_entries:c.compile_protections,accepted_import_receipt_sha256:S.accepted_pin.sha256,requirements_sha256:S.req_pin.sha256,execution_inputs_sha256:S.inputs_pin.sha256,harness_sha256:S.harness_pin.sha256,inventory_sha256:S.inv_pin.sha256,endpoint_plan_sha256:S.ep_pin.sha256,direct_full_acceptance_pending:false});
 for(const d of S.fulls)contract[d.plan_sha_field]=d.sha256;
 historical("compile_source/first_compile_contract.json");S.contract_pin=putj("compile_source/first_compile_contract.json",contract);
 let installer=common("install_new_source.py");
 installer=exact(installer,op.compile_contract_sha256,S.contract_pin.sha256);
 installer=installer.replaceAll("FROZEN_REVIEWED_FINITE_LABEL_SOURCE_ALL_IMPORTS_FULL","FROZEN_REVIEWED_FINITE_TRACE_LABEL_SOURCE_ALL_IMPORTS_FULL").replaceAll("PASS_NATIVE_FINITE_TRACE_LABEL_AGREEMENT_SOURCE_API","PASS_NATIVE_FINITE_TRACE_LABEL_SOURCE_API_REVIEW");
 S.installer_pin=derived("install_new_source.py",installer);
 const transport=transformed(JSON.parse(S.R["checkout_transport_contract.json"]));
 Object.assign(transport,{requirements_sha256:S.req_pin.sha256,index_sha256:S.index_pin.sha256,index_bytes:S.index_pin.bytes,git_tree:S.index.git_tree,payload_count:c.checkout_payloads,total_payload_bytes:c.checkout_bytes,maximum_payload_bytes:c.checkout_maximum,inherited_paths:94,inherited_locators:93,inherited_checkout_records:63});
 historical("checkout_transport_contract.json");S.transport_pin=putj("checkout_transport_contract.json",transport);
 let restorer=common("restore_inputs.py");
 restorer=exact(restorer,op.requirements_sha256,S.req_pin.sha256);
 restorer=exact(restorer,op.checkout_payload_index_sha256,S.index_pin.sha256);
 restorer=exact(restorer,S.old_index.git_tree,S.index.git_tree);
 restorer=numeric(restorer,[[H.pin(S.R["checkout_payload_index.json"]).bytes,S.index_pin.bytes],[63,c.checkout_payloads],[S.old_index.total_payload_bytes,c.checkout_bytes],[S.old_index.maximum_payload_bytes,c.checkout_maximum]]);
 S.restorer_pin=derived("restore_inputs.py",restorer);
 let guard=S.guard_template;
 for(const [key,value]of [["__DONOR_DESCRIPTORS__",S.donor_descriptors],["__FULL_DESCRIPTORS__",S.fulls],["__LOCATOR_DESCRIPTOR__",{path:"reference/inherited_locator_inventory.json",...S.loc_pin}],["__CURRENT_COUNTS__",c]])guard=exact(guard,key,T.py(value),1);
 S.guard_pin=derived("require_actual_dependencies.py",guard);
 S.official_helper_pin=S.donor_mapping["official/replay_owned_module.py"];
 S.official_wrapper_pin=derived("official/run_same_object.py",common("official/run_same_object.py"));
 S.producer_pin=derived("print_retained_diagnostics.py",common("print_retained_diagnostics.py"));
 S.decoder_pin=derived("owned_decoder/decode_owned_original.js",textBase("owned_decoder/decode_owned_original.js"));
 let workflow=textBase("workflow.yml.draft");
 workflow=workflow.replaceAll("reproduction/actual196_native_finite_trace_label_agreement_41ada/source_preparation",S.source_prefix);
 S.workflow_pin=derived("workflow.yml.draft",workflow);
 S.source_inputs=JSON.parse(S.I["source_input_manifest.json"]).files;
 const parentInventory={schema:"p196-native-finite-trace-label-original-source-inventory-v1",commit:S.source_commit,prefix:S.source_prefix,files:S.source_inputs,source_bytes_unchanged:true,source_only:true};
 historical("history/parent_source_inventory.json");S.parent_pin=putj("history/parent_source_inventory.json",parentInventory);
 need(S.source_inputs.length===7,"exact_seven_external_Root_source_paths");
 const shape=transformed(JSON.parse(S.R["expected_official_protection_shape.json"]));
 Object.assign(shape,{original_fixed_files:S.execution_inputs.protected_files,original_fixed_count:c.protected_paths,newly_bound_count:23,expected_complete_count:c.official_protections});
 historical("expected_official_protection_shape.json");S.shape_pin=putj("expected_official_protection_shape.json",shape);
 const stdout=transformed(JSON.parse(S.R["stdout_export_contract.json"]));stdout.producer={...stdout.producer,...descriptorFields(S.producer_pin)};
 historical("stdout_export_contract.json");S.stdout_pin=putj("stdout_export_contract.json",stdout);
 const decoderContract=transformed(JSON.parse(S.R["owned_decoder/binding_contract.json"]));
 decoderContract.decoder={...decoderContract.decoder,...descriptorFields(S.decoder_pin)};
 decoderContract.producer={...decoderContract.producer,...descriptorFields(S.producer_pin)};
 decoderContract.scope={module:S.module,source:S.source_pin,endpoint_count:2,endpoints:S.endpoints,accepted_dependencies:38,total_closure:39};
 decoderContract.parent_decoder={commit:S.donor_commit,source:descriptorFields(S.donor_mapping["owned_decoder/decode_owned_original.js"]),contract:descriptorFields(S.donor_mapping["owned_decoder/binding_contract.json"]),original_accepted_source_review:"982b6c0d830a24c82348332090e8033624291e5e",source_retained_without_evaluation:true};
 decoderContract.current_operations_commit=null;
 decoderContract.current_operations_binding_rule="The exact current operations commit, plan, source manifest and immutable decoder review must agree before Root activation. Historical donor pins are not current activation pins.";
 historical("owned_decoder/binding_contract.json");S.decoder_contract_pin=putj("owned_decoder/binding_contract.json",decoderContract);S.decoder_contract=decoderContract;
 const intake=transformed(JSON.parse(S.R["original_intake_contract.json"]));
 intake.decoder={...intake.decoder,...descriptorFields(S.decoder_pin)};intake.producer={...intake.producer,...descriptorFields(S.producer_pin)};
 historical("original_intake_contract.json");putj("original_intake_contract.json",intake);
 historical("stdout_budget.json");putj("stdout_budget.json",transformed(JSON.parse(S.R["stdout_budget.json"])));
 const scope=transformed(JSON.parse(S.R["scope_and_acceptance_contract.json"]));
 Object.assign(scope,{source_commit:S.source_commit,source:S.source_pin,source_api:{commit:S.source_api_commit,...S.api_pin},dependency_count:38,closure_count:39,physical_import_paths:76,prior_paths:c.protected_paths,distinct_payloads:c.distinct_payloads,prospective_compile_protections:c.compile_protections,prospective_official_protections:c.official_protections,original_prior_rows_preserved:94,original_payloads_preserved:93});
 scope.actual_receipt_requirements=[
  "Genuine provider source/run/job/attempt and exact workspace binding.",
  "One strict first compile of the unchanged 6464-byte reviewed source, exact raw source snapshot and object.",
  "All "+c.protected_paths+" prior inputs plus target source unchanged in the "+c.compile_protections+"-entry compile map.",
  "Exactly 38 accepted imported pairs and the identical new object in the 39-module closure.",
  "One original checker command for the new target and one fresh two-endpoint imported axiom audit.",
  "Separate original kernel and fresh-audit receipts bound to the original compile/helper receipt.",
  "Only propext, Classical.choice and Quot.sound in exact ordered endpoint output.",
  "All "+c.official_protections+" original/source verification protections unchanged.",
  "Complete raw original diagnostic custody and independent actual acceptance followed by Root adoption."
 ];
 scope.semantic_limits=JSON.parse(S.I["finite_trace_source_API_review.json"]).remaining_external_premises.concat(["No complete native encoder equivalence, native enablement or P196 result is claimed."]);
 historical("scope_and_acceptance_contract.json");putj("scope_and_acceptance_contract.json",scope);
 const plan=transformed(op),poolHistory={};
 for(const k of Object.keys(plan))if(k.startsWith("pool_full_")){poolHistory[k]=plan[k];delete plan[k];}
 plan.historical_donor_pool_fields=poolHistory;
 plan.donor_operations={commit:S.donor_commit,tree:"ce22b624d5aab45803bf20dc5e4d74f80088a325",owned_tree:S.donor_owned_tree,prefix:op.package,manifest:H.pin(S.R["source_manifest.json"]),review:H.pin(S.I["donor_operations_review.json"]),original_imports:33,original_paths:94,original_payloads:93,prior_source_comparisons_adopted_without_replay:1810};
 Object.assign(plan,{status:"BOUND_38_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION",package:S.prefix,branch:S.branch,workflow_path:S.workflow,module:S.module,source_bytes:6464,source_sha256:S.source_pin.sha256,source_git_blob:S.source_pin.git_blob,compile_preparation_commit:S.source_commit,source_api_review_commit:S.source_api_commit,source_api_review_sha256:S.api_pin.sha256,source_preparation_review_sha256:S.api_pin.sha256,accepted_dependencies:38,required_dependencies:38,pending_full_dependencies:0,target_closure:39,physical_import_paths:76,protected_paths:c.protected_paths,distinct_payloads:c.distinct_payloads,prospective_compile_protection_entries:c.compile_protections,prospective_official_protection_entries:c.official_protections,inherited_protected_paths:94,inherited_payload_locators:93,inherited_checkout_payloads:63,parent_source_files:7,parent_source_prefix:S.source_prefix,parent_source_inventory_sha256:S.parent_pin.sha256,checkout_payload_count:c.checkout_payloads,checkout_payload_bytes:c.checkout_bytes,checkout_maximum_payload_bytes:c.checkout_maximum,checkout_payload_tree:S.index.git_tree,direct_full_acceptance_pending:false});
 plan.source_API_Root_adoption={commit:S.parent,bytes:1833,sha256:"1bc6ca0fce0edc28ea790f86725de1aec256dcd5a58597b364f45c91879083d6",git_blob:"97ef13f48b38f956ab6648c0f835d532eab32dd3"};
 for(const d of S.fulls)plan[d.plan_sha_field]=d.sha256;
 const bindings={accepted_import_receipt_sha256:S.accepted_pin,compile_contract_sha256:S.contract_pin,endpoint_plan_sha256:S.ep_pin,execution_inputs_sha256:S.inputs_pin,harness_sha256:S.harness_pin,inventory_sha256:S.inv_pin,requirements_sha256:S.req_pin,restoration_additions_sha256:S.add_pin,checkout_payload_index_sha256:S.index_pin,checkout_transport_contract_sha256:S.transport_pin,dependency_guard_sha256:S.guard_pin,installer_sha256:S.installer_pin,restorer_sha256:S.restorer_pin,official_wrapper_sha256:S.official_wrapper_pin,official_helper_sha256:S.official_helper_pin,stdout_producer_sha256:S.producer_pin,owned_decoder_source_sha256:S.decoder_pin,owned_decoder_contract_sha256:S.decoder_contract_pin,expected_official_protection_shape_sha256:S.shape_pin,workflow_sha256:S.workflow_pin};
 for(const [key,d]of Object.entries(bindings))plan[key]=d.sha256;
 S.compile_paths=["first_compile_contract.json","harness/compile_new_module.py","harness/endpoint_plan.json","harness/execution_inputs.json","harness/import_inventory.json","independent_source_API_review.json",S.name+".lean.txt"];
 plan.compile_source_files=S.compile_paths.map(path=>({path,bytes:S.mapping["compile_source/"+path].bytes,sha256:S.mapping["compile_source/"+path].sha256}));
 historical("plan.json");S.plan_pin=putj("plan.json",plan);S.plan=plan;
 let coordinator=common("run_first_compile.py");
 coordinator=exact(coordinator,"['P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupPoolTransport']",T.py(S.direct),1);
 coordinator=coordinator.replaceAll("pool_full_acceptance_pending","direct_full_acceptance_pending");
 coordinator=exact(coordinator,"'pool_full_acceptance_sha256': plan['pool_full_acceptance_sha256'],","'native_finite_label_full_acceptance_sha256': plan['native_finite_label_full_acceptance_sha256'],\n        'native_cache_trace_full_acceptance_sha256': plan['native_cache_trace_full_acceptance_sha256'],",1);
 coordinator=coordinator.replaceAll("PASS_EXACT_ACCEPTED_POOL_FULL_FINITE_LABEL_IMPORT_BINDING","PASS_EXACT_ACCEPTED_NATIVE_LABEL_AND_CACHE_FULL_FINITE_TRACE_IMPORT_BINDING");
 coordinator=coordinator.replaceAll("BOUND_33_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION","BOUND_38_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION");
 coordinator=coordinator.replaceAll("len(parent_inventory['files']) == 30","len(parent_inventory['files']) == 7");
 coordinator=coordinator.replaceAll("All thirty reviewed finite-trace-label source-preparation files and retained history","All seven exact Root finite-trace source and reference paths");
 coordinator=coordinator.replaceAll("Actual 38-pair inventory with genuine PoolTransport FULL gate","Actual 38-pair inventory with genuine NativeFiniteLabel and CacheTrace FULL records");
 coordinator=exact(coordinator,H.pin(S.R["plan.json"]).sha256,S.plan_pin.sha256,1);
 S.coordinator_pin=derived("run_first_compile.py",coordinator);S.coordinator=coordinator;
 derived("run_first_compile.py.template",coordinator.replaceAll(S.plan_pin.sha256,"__PLAN_SHA256__"));
 const dispatch=transformed(JSON.parse(S.R["activation_dispatch_contract.json"]));
 Object.assign(dispatch,{branch:S.branch,workflow:S.workflow,package:S.prefix});
 const digests={plan_sha256:S.plan_pin.sha256,coordinator_sha256:S.coordinator_pin.sha256,source_manifest_sha256:null};
 for(const m of coordinator.matchAll(/'([^']+_sha256)': plan\['[^']+'\]/g))digests[m[1]]=plan[m[1]];
 dispatch.digest_bindings=digests;dispatch.digest_key_count=Object.keys(digests).length;
 dispatch.independent_review_consumers=[...new Set([...coordinator.matchAll(/review\['([^']+)'\]/g)].map(m=>m[1]).concat(Object.keys(digests)))];
 dispatch.source_manifest_sha256_binding="Exact final immutable source_manifest.json digest is supplied at Root candidate construction; no self-hash cycle.";
 historical("activation_dispatch_contract.json");putj("activation_dispatch_contract.json",dispatch);S.dispatch=dispatch;S.current_digest_bindings=digests;
 putj("metadata/finite_trace_program_derivations.json",{schema:"p196-finite-trace-donor-source-derivation-summary-v2",constructor:"explicit V8 pure text/data continuation",python_constructor_invocations:0,donor_commit:S.donor_commit,programs:S.derivations,unchanged_helper_programs:["official/replay_owned_module.py",...Object.keys(S.donor_mapping).filter(k=>k.startsWith("helpers/")).sort()],all_subject_program_invocations:0,all_old_validator_invocations:0});
 putj("metadata/finite_trace_derived_counts.json",{schema:"p196-finite-trace-exact-current-counts-v1",...c,old_paths:94,old_payloads:93,old_checkout_entries:63,original_paths_and_locators_preserved:true,all_counts_and_byte_totals_derived_from_actual_current_rows:true});
 putj("metadata/finite_trace_no_execution_checkpoint.json",{schema:"p196-finite-trace-construction-checkpoint-v2",construction_environment:"V8 pure data/text; executor offline",python_constructor_invocations_after_FULL:0,source_only:true,compiled:false,execution_authorized:false,actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,all_subject_original_decoder_runtime_compiler_ref_calls:0,P196:"UNRESOLVED"});
 historical("README.md");
 put("README.md","# NativeFiniteTraceLabelAgreement first compilation preparation\n\nCurrent source: 6464 bytes. Imports: 38; target closure: 39. Genuine Root NativeFiniteLabel 和 CacheTrace FULL records are pinned. The new target remains uncompiled.\n\nAccepted donor: "+S.donor_commit+". All 94 prior destinations, 93 payload locators 和 63 checkout entries remain unchanged. Current protections: "+c.protected_paths+" restoration, "+c.compile_protections+" compile, "+c.official_protections+" official. Checkout: "+c.checkout_payloads+" payloads, "+c.checkout_bytes+" bytes, maximum "+c.checkout_maximum+" bytes.\n\nThis source-only packet was constructed through explicitly retained V8 data transformations after executor disconnection. The archived Python draft was not invoked after FULL recovery. Exact forward/inverse program deltas 和 unchanged helper aliases are retained. No subject, decoder, compiler, runtime, original intake, old validator or ref operation ran during construction.\n\nProposed: one strict new-target compile, one same-object kernel replay 和 one fresh two-endpoint imported audit. Limits: 60 seconds per stage, 8 GiB, one Lean thread, stack 262144 KiB 和 fatal warnings. Root owns activation 和 original intake. Separate current operations 和 decoder source reviews remain required.\n\nSame pool, label 和 assignment remain fixed; native capture authenticity, pool authenticity, Closed M 和 old-CNF satisfaction remain premises. Native enablement, complete encoder equivalence 和 P196 resolution are not claimed.\n");
 S.completed_stages.push("B");return {stage:"B",new_checks:S.checks.length,paths:Object.keys(S.mapping).length,plan:S.plan_pin,coordinator:S.coordinator_pin,dispatch_fields:Object.keys(digests).length};
}