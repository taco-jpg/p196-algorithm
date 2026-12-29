function build229Metadata(B,C,E,H) {
 const p=x=>JSON.stringify(x,null,2)+"\n",copy=x=>JSON.parse(JSON.stringify(x)),pin=x=>H.fingerprint(x),need=(v,s)=>{if(!v)throw Error("Sole229 metadata: "+s);};
 const files={...C.files},oldInput=JSON.parse(B["INPUT_BINDINGS.json"]),oldTemplate=JSON.parse(B["ACTIVATION.TEMPLATE.json"]),T=E.target;
 for(const path of Object.values(oldInput.pin_paths))if(!Object.prototype.hasOwnProperty.call(files,path)){need(typeof B[path]==="string","whole reused body "+path);files[path]=B[path];}
 for(const path of ["PUBLIC_EVIDENCE_EXPORT.py","METADATA_INVERSE_REFERENCE.js","STANDARD_LIBRARY_PINS.json"])files[path]=B[path];
 const parentPaths={"ROOT_COMPONENT_ADMISSION.json":E.parent_admission,"OBJECT_TRANSPORT.json":E.parent_transport,"LEAN_VERIFICATION.redacted.json":E.parent_receipt,"source/OneEightLow111SmallSurvivorSuccessor.lean.txt":E.parent_source,"source/OneEightLow111SmallSurvivorSuccessorAudit.lean.txt":E.parent_audit};
 for(const [path,body]of Object.entries(parentPaths))files["accepted228/"+path]=body;
 Object.assign(files,{
 "reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json":E.source_peer,
 "reference/source_peer/PEER_COMPLETE.json":E.source_peer_descriptor,
 "reference/source_peer/PEER_READBACK.json":E.source_peer_readback,
 "reference/source_author/SOURCE_HANDOFF.json":E.source_handoff,
 "reference/source_author/SOURCE_READBACK.json":E.source_readback,
 "reference/baseline228r1/INDEPENDENT_CURRENT_CONTROL_REVIEW.json":E.control_peer,
 "reference/baseline228r1/PEER_COMPLETE.json":E.control_peer_descriptor,
 "reference/baseline228r1/PEER_READBACK.json":E.control_peer_readback,
 "reference/transport02/INDEPENDENT_CURRENT_CONTROL_REVIEW.json":E.transport_peer,
 "reference/transport02/PEER_COMPLETE.json":E.transport_peer_descriptor,
 "reference/transport02/PEER_READBACK.json":E.transport_peer_readback,
 "reference/transport02/TRANSPORT02_DELTA.json":E.transport_delta,
 "failure_bootstrap429/ROOT_BOOTSTRAP_FAILURE.json":E.bootstrap_failure,
 "failure_bootstrap429/ACTUAL_JOB.log":E.bootstrap_log,
 "history/FROZEN229_DRAFT_CARRIER.json":E.frozen_draft,
 "history/FROZEN229_DRAFT_READBACK.json":E.frozen_draft_readback,
 "reference/DATA_BASE64_PARSER_PEER.json":E.data_parser_peer});
 for(const path of ["ACCEPTED_OBJECT_IDENTITIES_51.json","source/OneEightLow111SmallSurvivorSuccessor.lean.txt","source/OneEightLow111SmallSurvivorSuccessorAudit.lean.txt"]){
  if(Object.prototype.hasOwnProperty.call(files,path)){files["reference/baseline228r1/"+path]=files[path];delete files[path];}
 }
 const actual=JSON.parse(E.parent_admission);
 need(actual.root_independent_checks.length===44&&actual.root_independent_checks.every(x=>x.pass),"actual44 Root intake");
 const sourceAuthority={
 schema:"p196-sole229-current-genuine-source-authority-v1",status:"GENUINE_SOURCE_ONLY_AUTHORITY_NATIVE229_PENDING",
 mathematical_author:"/root",reviewer:"/root/cap_continuation",current_source:pin(E.source),full_literal_audit:pin(E.audit),
 source_publication:"4b168db735e90eaec4b9780016e5fecbdfcd4c41",source_handoff:pin(E.source_handoff),
 peer_publication:"acb66e4413738cb6b8d52c329ca1bdf65fd60d20",main:pin(E.source_peer),descriptor:pin(E.source_peer_descriptor),readback:pin(E.source_peer_readback),
 comparisons:158,assessments:18,public_arities:[17,18],full_literal_arities:[17,18],literal_declarations:2,source_queries:4,audit_queries:4,
 source_or_audit_changes_since_peer:0,source_suite_rerun:0,original26_wrapper_selected:false,actual_parent228_admission:E.parent_admission_ref,
 qualification:"Reuse the exact whole229 source peer. Its preparation-time pending-parent note remains historical; actual repaired228 is now admitted. Source229 itself remains uncompiled in this preparation."
 };
 files["CURRENT_SOURCE_AUTHORITY.json"]=p(sourceAuthority);
 const baseline={
 schema:"p196-sole229-executed228r1t2-control-baseline-v1",scope:"228r1t2",executed:true,
 runner:pin(B["HOSTED_RUNNER.py"]),workflow:pin(B["HOSTED_WORKFLOW.yml.txt"]),inputs:pin(B["INPUT_BINDINGS.json"]),template:pin(B["ACTIVATION.TEMPLATE.json"]),
 genuine_control_peer:pin(E.control_peer),control_comparisons:215,control_assessments:14,
 genuine_transport_peer:pin(E.transport_peer),transport_comparisons:69,transport_assessments:12,
 transport_publication:"b4c01d10969fdb29dc44b62874eb674b1fdd73a7",actual_admission:E.parent_admission_ref,
 original_receipt:E.parent_receipt_ref,object_transport:E.parent_transport_ref,
 native:actual.native,original_three_gates:actual.actual_gate_commands,actual_source:actual.exact_source,actual_audit:actual.exact_audit,
 actual_root_checks:44,native_or_provider_stage_repeats:0,raw_native_receipt_parsed_or_reserialized:false,
 qualification:"The same b9f4 runner with approved transport02 workflow actually passed all three repaired228 gates. Only DATA decoding changed afterward. Actual228 is now one mathematical provider for229; no accepted stage repeats."
 };
 files["EXECUTED_BASELINE228.json"]=p(baseline);
 const additions=[
 {kind:"actual224_and227_closed_Root_report",source:"Root supplied actual shared checkpoint",commit:"2f189887004df7efb528b14ef8682fa60d4a3fe2",prior_known_lower_bound_seconds:"5617.1150358809926",events:[{scope:"224",publication:"abdfb96c5d3403a8822daffb87571d868c3af5f7",charge_seconds:"29.145367693",Root_actual_checks:46},{scope:"227",publication:"3c6fc14e605778fe642edd11a6234d032b00ecba",charge_seconds:"40.714909324",Root_actual_checks:44}],known_lower_bound_seconds:"5686.9753128979926",already_counted_once:true},
 {kind:"repaired228_bootstrap429_before_controller",failure_pin:pin(E.bootstrap_failure),log_pin:pin(E.bootstrap_log),native_run_id:52527524643,native_or_provider_stages:0,controller_started:false,bootstrap_transport_seconds:null,unknown_transport_cost_is_not_zero:true,admission:false},
 {kind:"actual_repaired228_admitted",publication:E.parent_admission_ref.commit,Root_admission:E.parent_admission_ref,raw_receipt:E.parent_receipt_ref,original_native_run_id:52529729731,actual_whole_wrapper_seconds:"92.621486415",prior_known_lower_bound_seconds:"5686.9753128979926",known_lower_bound_seconds:"5779.5967993129926",already_counted_once:true,leaf_seconds_included_not_added:true,actual_Root_checks:44,original_charge_scope:actual.cost.original_charge_scope,optional_transport_not_zero_claimed:true,source_or_object_changed_by_DATA_parser:false}
 ];
 const accounting={schema:"p196-sole229-current-observed-accounting-v1",status:"OBSERVED_ROOT_CLOSED_PARENT_FRESH_ACTIVATION_LEDGER_UNSET",known_lower_bound_seconds:"5779.5967993129926",exact_total_seconds:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED",fresh_activation_ledger:null,previous_observation:pin(B["CURRENT_ACCOUNTING_OBSERVATION.json"]),closed_additions:additions,prior_failed228_whole_wrapper_seconds:"63.810028137",prior_failed_leaf_included_not_added:"36.694869217",prior_DATA228_transport_separate:"2.005219636",raw_native_receipts_parsed_or_reserialized:false,qualification:"All charges are retained once. The unknown70705 remainder and unquantified429 transport remain explicit. Root binds any later actual cost into fresh operative authority."};
 files["CURRENT_ACCOUNTING_OBSERVATION.json"]=p(accounting);
 const history=JSON.parse(B["PRESERVED_HISTORY.json"]);need(Array.isArray(history.events),"retained event array");
 history.events.push(...additions);history.latest_observation=accounting;
 history.current229_scope={target:T.module,source:pin(E.source),audit:pin(E.audit),providers:C.counts.selected,historical_identities:C.counts.historical,encoded_parts:C.total_parts,actual228_baseline:pin(files["EXECUTED_BASELINE228.json"]),native_authority:false};
 files["PRESERVED_HISTORY.json"]=p(history);
 const actor=JSON.parse(B["ROOT_CURRENT_ACTOR_REQUIREMENT.json"]);
 Object.assign(actor,{scope_id:"229",scope:"Fresh actual bowen/797 claim, fence, expiry and unique activation required for sole229. All consumed228/228r1/228r1t2 grants remain historical.",latest_known_lower_bound:accounting.known_lower_bound_seconds,native_authority:false,task:null,fence:null,expiresAt:null});
 files["ROOT_CURRENT_ACTOR_REQUIREMENT.json"]=p(actor);
 const template=copy(oldTemplate);
 Object.assign(template,{enabled:false,status:"DISABLED_SOLE229_CURRENT_REVIEW_FRESH_ROOT797_AUTHORITY_REQUIRED",activation_id:null,approved_preparation_commit:null,approved_runner_sha256:pin(files["HOSTED_RUNNER.py"]).sha256,approved_workflow_sha256:pin(files["HOSTED_WORKFLOW.yml.txt"]).sha256,target_order:[T.module],maximum_new_targets:1,physical_custody_sha256:pin(files["ACCEPTED_OBJECT_IDENTITIES_52.json"]).sha256,closed_manifest_pin:[pin(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,pin(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256],current_control_review_pin:null,approved_task_id:null,task:null,scope_id:"229"});
 template.provider_restoration.accepted_modules=C.counts.selected;
 template.deduplication={no_other_selected_target_launch_active:false,no_observed_selected_target_acceptance:false,old70705_unknown_not_reinterpreted:true,selected_target_scope_checked:false};
 template.prior_accounting.all_column50_known_lower_bound_seconds=null;template.prior_accounting.historical_evidence.push(...additions);
 template.activation_instructions="Disabled sole229 only. Root must supply a fresh current797 task/fence/expiry, current genuine control review, unique activation, deduplication and operative ledger. Restore the exact36 admitted original providers from72 parts; all52 historical rows are bound. Compile/replay/full17/18 literal audit only the unchanged229 target with4+4 outputs. Do not reuse consumed228 grants or repeat any provider stage. Preserve original failed228, bootstrap429 and70705 unknown history.";
 template.latest_root_accounting_observation=accounting;template.reused_genuine_source_peer=sourceAuthority;template.executed_current_baseline228=baseline;template.admitted_supplier228=C.parentRow.admission;
 files["ACTIVATION.TEMPLATE.json"]=p(template);
 const input=copy(oldInput);
 Object.assign(input,{schema:"p196-sole229-disabled-input-bindings-v1",status:"DISABLED_CURRENT_CONTROL_PEER_AND_FRESH_ROOT797_AUTHORITY_REQUIRED",proposed_root:"research/checkpoints/matched-eight-second-successor-core-hosted229",proposed_workflow:".github/workflows/p196-matched-eight-second-successor-core-accepted.yml",native_result_schema:"p196-matched-eight-second-successor-core-hosted-native-result-v1",artifact_name_pattern:"p196-matched-eight-second-successor-native-{run_id}-{run_attempt}",ordered_targets:[T],scope_id:"229"});
 input.source_scope={generic_only:true,public_arities:[17,18],full_literal_arities:[17,18],literal_declarations:2,source_outputs:4,audit_outputs:4,total_outputs:8,embedded_examples:0,wrapper26_selected:false,source_or_audit_changes_since_genuine_peer:0};
 const selection=copy(oldInput.provider_selection);delete selection.selected35;
 Object.assign(selection,{separately_admitted:["OneEightLow111ZeroNineFiniteRun","OneEightLow111FifteenSixReduction","OneEightLow111SmallSurvivorSuccessor"],selected36:C.derived_order,recorded_identity_count:C.counts.historical,total_object_bytes:C.total_bytes,encoded_parts:C.total_parts,all51_baseline_identity_rows_unchanged:true,all35_baseline_carrier_rows_unchanged:true,all62_baseline_part_rows_unchanged:true,actual_parent228_selected:true});
 input.provider_selection=selection;input.count_joins=C.counts;input.reused_control_baseline=baseline;input.reused_source_peer=sourceAuthority;input.accounting=accounting;
 input.qualification="Disabled sole229 DATA preparation from actually admitted228r1t2. Exact36 providers/52 identities/72 parts, two full17/18 literals and4+4 outputs. Fresh authority remains absent. Original source peer158/18 and old control suites are reused without execution; only current adapter checks run. No physical restoration, native/provider stage, executor probe or ref mutation.";
 input.authority={task:null,grant:null,activation_id:null,current_control_review:null,operative_ledger:null};input.required_actual_actor={owner:"bowen",agentNumber:797,task:null,fence:null,expiresAt:null};
 function renamePin(oldKey,newKey){input.pins[newKey]=input.pins[oldKey];input.pin_paths[newKey]=input.pin_paths[oldKey];delete input.pins[oldKey];delete input.pin_paths[oldKey];}
 renamePin("identity51","identity52");input.pin_paths.identity52="ACCEPTED_OBJECT_IDENTITIES_52.json";renamePin("closed35","closed36");renamePin("current_root_accounting","historical_closed225_226_accounting");
 for(const key of ["repair_source_peer","repair_peer_descriptor","repair_peer_readback","repair_peer_carrier","repair_delta","repair_author_report"])renamePin(key,"historical228_"+key);
 input.pin_paths.source="source/"+T.module+".lean.txt";input.pin_paths.full_literal_audit="source/"+T.module+"Audit.lean.txt";
 Object.assign(input.pin_paths,{parent228_admission:"accepted228/ROOT_COMPONENT_ADMISSION.json",parent228_receipt:"accepted228/LEAN_VERIFICATION.redacted.json",parent228_transport:"accepted228/OBJECT_TRANSPORT.json",provider228_source:"accepted228/source/OneEightLow111SmallSurvivorSuccessor.lean.txt",provider228_full_audit:"accepted228/source/OneEightLow111SmallSurvivorSuccessorAudit.lean.txt",executed228_baseline:"EXECUTED_BASELINE228.json",baseline228_current_control_peer:"reference/baseline228r1/INDEPENDENT_CURRENT_CONTROL_REVIEW.json",baseline228_transport_peer:"reference/transport02/INDEPENDENT_CURRENT_CONTROL_REVIEW.json",baseline228_transport_delta:"reference/transport02/TRANSPORT02_DELTA.json",current_accounting_observation:"CURRENT_ACCOUNTING_OBSERVATION.json",current_source_authority:"CURRENT_SOURCE_AUTHORITY.json",bootstrap429_failure:"failure_bootstrap429/ROOT_BOOTSTRAP_FAILURE.json",bootstrap429_log:"failure_bootstrap429/ACTUAL_JOB.log"});
 for(const [key,path]of Object.entries(input.pin_paths)){need(typeof files[path]==="string","current input target exists "+key+" "+path);input.pins[key]=pin(files[path]);}
 files["INPUT_BINDINGS.json"]=p(input);
 files["ACTIVATION_REQUIREMENTS.json"]=p({scope_id:"229",native_authority:false,current_actor:{owner:"bowen",agentNumber:797,task:null,fence:null,expiry:null},required_before_activation:["Genuine independent review of these exact current controls.","Root supplied fresh task, lease, unique activation, operative ledger and deduplication.","Exact36 accepted providers,52 historical identities and72 pinned parts restored without any provider compilation or replay.","Exact unchanged229 source and full17/18 literal audit with all4+4 outputs.","Retain original failed228, bootstrap429 and every actual prior charge, with70705 exact total null."],source_authority:sourceAuthority,executed_baseline:baseline,observed_accounting:accounting,operative_ledger:null});
 files["README.md"]="# Sole229 disabled native preparation\n\nTarget: OneEightLow111MatchedEightSecondSuccessor only. The original26 consumer is excluded.\n\nThe exact Root-authored source has the existing genuine158/18 source peer. Its17/18 interfaces, two full literals 和4+4 ordered outputs remain exact. The actually admitted repaired228 engine 和 transport02 opening-retry block are reused through full reversible deltas.\n\nThe reachable closure is36 admitted providers,52 historical identities,72 original encoded parts 和81,937,768 raw provider bytes. All prior35 carrier rows 和51 identity rows remain exact. Only the actual repaired228 original object is appended. No provider rebuild/replay is permitted.\n\nCurrent observed lower bound:5779.5967993129926 seconds. Exact total remains null because70705 is INTERRUPTED_UNKNOWN. Original failed228, bootstrap429 和 all closed costs remain preserved. Fresh task/grant/operative ledger/activation are null. Native229 has not run.\n";
 return {files,sourceAuthority,baseline,accounting};
}
