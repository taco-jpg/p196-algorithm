function buildFinal236Bindings(base,assets,C,H,metadataDelta236){
 const clone=v=>JSON.parse(JSON.stringify(v)),json=v=>JSON.stringify(v,null,2)+"\n",pin=H.fingerprint;
 const files={...base,...assets},history={},changed=[];
 function put(p,raw){if(base[p]!==undefined&&base[p]!==raw){history[p]=base[p];changed.push(p);}files[p]=raw;}
 const source=C.source,peer=C.peer,failure=C.failure;
 const oldTarget=JSON.parse(base["HOSTED_RUNNER.py"].match(/^TARGETS = (.+)$/m)[1])[0];
 const target={...oldTarget,source_origin_handoff:C.sourceDescriptor.git_blob_sha1,source_review_blob:peer.main.git_blob_sha1,
 source_peer_descriptor:"",source_peer_readback:"",source_peer_carrier:"",
 source_review_scope:"Composite source authority: original Cap161/20 and Root68/9 remain historical coverage; Root15/8 independently approves the final two private-header binder spelling changes. All24 proof bodies,23 other declarations,public17/17/full audit/4+4 are exact. One private header changes only aBit/bBit to _aBit/_bBit. Final source remains uncompiled.",
 source_pin:[source.bytes,source.sha256],source_git_sha1:source.git_blob_sha1,
 source_review_publication_status:"GENUINE_ROOT15_8_FINAL_BINDER_REVIEW_PUBLISHED_SOURCE_ONLY",
 source_review_publication:peer.publication,source_review_path:"",
 source_repair_member_index:C.sourceIndex.git_blob_sha1,source_repair_readback:C.sourceReadback.git_blob_sha1};
 const before=base["HOSTED_RUNNER.py"].match(/^TARGETS = .+$/m)[0],after="TARGETS = "+JSON.stringify([target]);
 const runner=base["HOSTED_RUNNER.py"].replace(before,after),oldHash=pin(base["HOSTED_RUNNER.py"]).sha256,newHash=pin(runner).sha256;
 if(runner.replace(after,before)!==base["HOSTED_RUNNER.py"]||base["HOSTED_WORKFLOW.yml.txt"].split(oldHash).length!==3)throw Error("runner/hash inverse");
 const workflow=base["HOSTED_WORKFLOW.yml.txt"].split(oldHash).join(newHash);
 if(workflow.split(newHash).join(oldHash)!==base["HOSTED_WORKFLOW.yml.txt"])throw Error("workflow inverse");
 put("HOSTED_RUNNER.py",runner);put("HOSTED_WORKFLOW.yml.txt",workflow);put("source/OneEightLow111ThirteenSevenContraction.lean.txt",assets["reference/final236r1/packet/draft/OneEightLow111ThirteenSevenContraction.lean"]);
 const controllerDelta={schema:"p196-sole236r1-final-binding-controller-delta-v1",baseline_descriptor:C.previousControlDescriptor,
 baseline_runner:pin(base["HOSTED_RUNNER.py"]),current_runner:pin(runner),baseline_workflow:pin(base["HOSTED_WORKFLOW.yml.txt"]),current_workflow:pin(workflow),
 runner_groups:[{id:"final_source_and_composite_source_authority",before,after,occurrences:1}],
 workflow_groups:[{id:"current_runner_hash_only",before:oldHash,after:newHash,occurrences:2}],whole_forward_inverse:true,
 qualification:"Only TARGETS metadata and two workflow hash occurrences change from frozen02b229e0. Every executable function/provider/runtime/resource/parser/stage/cleanup/task/ledger gate is byte-identical. No scope/path or native authority changes."};
 put("EXACT_CONTROLLER_DELTA.json",json(controllerDelta));
 const priorAuthority=JSON.parse(base["CURRENT_SOURCE_AUTHORITY.json"]);
 const authority={...priorAuthority,schema:"p196-sole236r1-final-composite-source-authority-v1",status:"GENUINE_FINAL_SOURCE_ONLY_BINDER_REPAIR_APPROVED_NATIVE_PENDING",
 source,source_handoff:C.sourceDescriptor,source_member_index:C.sourceIndex,source_readback:C.sourceReadback,
 source_publication:peer.publication,source_publication_root:peer.root,genuine_peer:peer.main,genuine_peer_path:null,
 peer_descriptor:null,peer_readback:null,peer_complete_member_index:null,
 peer_locator_qualification:"Exact genuine Root main is whole-bound by its actual Git blob and published commit/root. No specific peer path or separate descriptor/readback/carrier was supplied; none is invented.",
 current_source_comparisons:15,proof_interface_assessments:8,prior_repair_authority:priorAuthority,
 prior68_suite_runs:0,current15_suite_runs:0,author80_suite_runs:0,private_binders_renamed:2,private_header_spelling_changes:1,
 all24_proof_bodies_exact:true,other23_whole_declarations_exact:true,final_delta_bytes:2,source_byte_delta:36,full_original_failure_recovery_pending:false,
 qualification:"Cap authored both source corrections and these controls. Original independent Cap161/20,genuine Root68/9,and genuine Root15/8 form the retained source-only authority chain. One private header changes spelling only; public17/17/full audit/4+4 stay exact. Complete original failure is bound; Audit current-control review and fresh Root797 authority/accounting remain required."};
 put("CURRENT_SOURCE_AUTHORITY.json",json(authority));
 const oldFailure=JSON.parse(base["ORIGINAL236_FAILURE_CLOSURE.REQUIRED.json"]);
 const closedFailure={...oldFailure,status:"COMPLETE_ORIGINAL_FAILED_RECEIPT_ZERO_ADMISSION_BOUND",
 known_locations:[...oldFailure.known_locations,{line:199,column:5,declaration:"thirteen_original_reflected_r_one",message:"unused variable aBit"},{line:199,column:18,declaration:"thirteen_original_reflected_r_one",message:"unused variable bBit"}],
 whole_original_log:failure.log,whole_original_receipt:failure.receipt,Root_failed_native_intake:failure.intake,unique_cost_event:failure.cost,
 whole_wrapper_seconds:"30.758123839",leaf_seconds:"4.969645132",unknown_cost_not_zero:false,additional_source_errors_not_excluded:false,
 full_log_distinct_error_locations:[[109,4],[135,4],[199,5],[199,18]],full_original_log_recovered:true,actual_failure_publication:failure.publication,actual_failure_root:failure.root,Root_intake_checks:23,
 original_unredacted_receipt_identity:failure.originalReceiptIdentity,raw_native_receipt_parsed_or_reserialized:false,
 whole_cost_already_counted_once:true,leaf_added_separately:false,DATA_transport_seconds_separate:"0.857126432",
 prior_known_lower_bound_seconds:"7607.8796927499926",current_known_lower_bound_seconds:"7638.6378165889926",
 original_excerpt_qualification_preserved:true,initial_location_description_correction:"Root first described tuple locals, then corrected the two unused names to private theorem header binders; no tuple-body edit occurred.",
 resolution_requirement:"Actual complete original236 receipt/log/Root23 intake/unique cost are bound. Root must retain this closure and later events in fresh accounting; source return1,replay/audit UNRUN,zero admission remain unchanged.",
 runtime_scope:"Existing executable gates are unchanged. This resolved evidence is a current-review/Root-activation binding, not an added runtime predicate or native grant."};
 put("ORIGINAL236_FAILURE_CLOSURE.REQUIRED.json",json(closedFailure));
 const account={...JSON.parse(base["CURRENT_PREPARATION_ACCOUNTING.json"]),status:"ROOT_CLOSED_ORIGINAL236_LOWER_BOUND_OBSERVATION_ONLY",known_lower_bound_seconds:"7638.6378165889926",
 original236:{status:"COMPLETE_FAILED_SOURCE_ZERO_ADMISSION_COUNTED_ONCE",run_id:52566220200,job_id:162646086520,head:"ee97c7491c52c5e827a8f3850f8023f046caacfe",source_returncode:1,admission:false,
 whole_original_receipt:failure.receipt,whole_original_log:failure.log,Root_failed_native_intake:failure.intake,whole_wrapper_seconds:"30.758123839",unique_cost_event:failure.cost,
 unknown_not_zero:false,leaf_seconds:"4.969645132",leaf_seconds_added:false,DATA_transport_seconds_separate:"0.857126432",Root_counted_once:true,added_again_by_this_preparation:false},
 previous_frozen_observation_pin:pin(base["CURRENT_PREPARATION_ACCOUNTING.json"]),previous_known_lower_bound_seconds:"7607.8796927499926",current_operative_ledger:null,
 qualification:"Root closed original236 whole30.758123839 once, advancing7607.8796927499926 to7638.6378165889926. Its4.969645132 leaf is included, never added separately; DATA0.857126432 is separate. Earlier history remains exact; exact total stays null plus70705 INTERRUPTED_UNKNOWN/UNQUANTIFIED. Root binds all later events before activation."};
 put("CURRENT_PREPARATION_ACCOUNTING.json",json(account));
 const baseline={...JSON.parse(base["BASELINE_ACTUAL_CONTROL_BINDINGS.json"]),status:"ACTUAL_FAILED_SOURCE_ZERO_ADMISSION_FULL_RECEIPT_BOUND",
 opaque_receipt:failure.receipt,unique_cost_event:failure.cost,unique_whole_seconds:"30.758123839",raw_compile_log:failure.log,Root_failure_intake:failure.intake,actual_failure_publication:failure.publication,
 qualification:"Actual original236 controls are execution lineage only. Complete receipt/log/Root23 intake and30.758123839 unique whole charge are bound;source return1,replay/audit UNRUN,zero admission preserved. No old grant or accepted provider proof is reused."};
 put("BASELINE_ACTUAL_CONTROL_BINDINGS.json",json(baseline));

 const graph={...JSON.parse(base["SOURCE_IMPORT_CLOSURE.json"]),source};put("SOURCE_IMPORT_CLOSURE.json",json(graph));
 const query={...JSON.parse(base["QUERY_INVENTORY.json"]),source,compile_gate:"Strict repaired source compile: four unchanged ordered outputs;18945-byte source"};put("QUERY_INVENTORY.json",json(query));
 const scope={...JSON.parse(base["PREPARATION_SCOPE.json"]),status:"DISABLED_CURRENT_CONTROL_REVIEW_AND_FRESH_ROOT_REQUIRED",source_comparisons:15,source_assessments:8,
 source_byte_delta_from_failed_original:36,private_header_binder_spelling_changes:2,original_failure_closure_pending:false,
 source_repair_authority_chain:[{comparisons:161,assessments:20},{comparisons:68,assessments:9},{comparisons:15,assessments:8}]};put("PREPARATION_SCOPE.json",json(scope));
 const review={...JSON.parse(base["CURRENT_CONTROL_REVIEW.REQUIRED.json"]),current_source_peer:peer.main,
 original236_failure_closure:pin(files["ORIGINAL236_FAILURE_CLOSURE.REQUIRED.json"]),original236_closure_status:"COMPLETE_ROOT_ACTUAL_FAILURE_BOUND",
 requirement:"Audit is designated current-control reviewer. Complete original236 receipt/log/Root23 intake/unique cost are bound. Reuse prior unaffected6/4 inverse/37 observations without rerun; inspect only final source/provenance/failure/ledger binding delta. Root alone supplies fresh797 task/fence/expiry/deduplication/latest accounting. Source15/8+68/9+161/20 is not control approval."};
 put("CURRENT_CONTROL_REVIEW.REQUIRED.json",json(review));
 const template=JSON.parse(base["ACTIVATION.TEMPLATE.json"]);
 Object.assign(template,{status:"DISABLED_SOLE236_REPAIR01_FINAL_SOURCE_CURRENT_PEER_FRESH_ROOT_REQUIRED",approved_runner_sha256:pin(runner).sha256,approved_workflow_sha256:pin(workflow).sha256,
 latest_root_accounting_observation:account,executed_control_baseline236:baseline,original236_failed_run:closedFailure,original236_failure_closure_pin:pin(files["ORIGINAL236_FAILURE_CLOSURE.REQUIRED.json"]),
 reused_genuine_source_peer:{...template.reused_genuine_source_peer,current_repair_peer:peer.main,current_comparisons:15,current_assessments:8,current_publication:peer.publication,prior_repair_authority:priorAuthority,current_control_approval:false},
 activation_instructions:"DISABLED sole236repair01 selects final18945-byte source and unchanged17534-byte full17/17 audit,4+4 outputs. Complete original236 failure and unique30.758123839 cost are bound. Root must bind genuine current Audit review,fresh797 task/fence/expiry/deduplication/latest accounting. Original grants are consumed; no provider native. Composite source15/8+68/9+161/20 does not authorize launch."});
 put("ACTIVATION.TEMPLATE.json",json(template));
 const input=JSON.parse(base["INPUT_BINDINGS.json"]);
 Object.assign(input,{status:"DISABLED_FINAL_SOURCE_FULL_FAILURE_BOUND_CURRENT_PEER_AND_FRESH_ROOT_REQUIRED",ordered_targets:[target],accounting:account,reused_control_baseline:baseline,
 source_scope:{...input.source_scope,source_status:"SOURCE_ONLY_FINAL_BINDER_REPAIR_UNCOMPILED_GENUINE_ROOT15_8_PASS",source_proof_repair_byte_delta:36,private_header_binder_spelling_changes:2,whole_original_failure_pending:false},
 reused_source_peer:{...input.reused_source_peer,current_repair_main:"reference/final236r1/ROOT_FINAL_SOURCE_REVIEW.json",publication:peer.publication,comparisons:15,assessments:8,
 source_origin_descriptor:"reference/final236r1/SOURCE_COMPLETE.json",source_member_index:"reference/final236r1/MEMBER_INDEX.json",source_readback:"reference/final236r1/SOURCE_READBACK.json",prior_repair_authority:priorAuthority},
 authority:{...input.authority,original236_failure_closure:pin(files["ORIGINAL236_FAILURE_CLOSURE.REQUIRED.json"])},
 qualification:"Disabled final236repair01 binds finald52c source,exact813c audit,genuine15/8+68/9+161/20 source chain and complete actual236 failure/cost. Only TARGETS metadata and workflow hash change from02b229e0. All36/52/72/81937768 providers,engine/parser/resources/same-object/cleanup/task gates remain exact. Current control peer and fresh797 native authority/accounting remain unset."});
 const bindings={runner:"HOSTED_RUNNER.py",workflow:"HOSTED_WORKFLOW.yml.txt",activation_template:"ACTIVATION.TEMPLATE.json",closure_graph:"SOURCE_IMPORT_CLOSURE.json",source:"source/OneEightLow111ThirteenSevenContraction.lean.txt",
 source_peer:"reference/final236r1/ROOT_FINAL_SOURCE_REVIEW.json",source_author_handoff:"reference/final236r1/SOURCE_COMPLETE.json",
 source_repair_index:"reference/final236r1/MEMBER_INDEX.json",source_repair_readback:"reference/final236r1/SOURCE_READBACK.json",
 query_inventory:"QUERY_INVENTORY.json",current_accounting:"CURRENT_PREPARATION_ACCOUNTING.json",baseline_actual:"BASELINE_ACTUAL_CONTROL_BINDINGS.json",
 current_source_authority:"CURRENT_SOURCE_AUTHORITY.json",exact_current_controller_delta:"EXACT_CONTROLLER_DELTA.json",original236_failure_required:"ORIGINAL236_FAILURE_CLOSURE.REQUIRED.json",
 source_proof_delta:"reference/final236r1/packet/PRIVATE_BINDER_DELTA.json",original236_full_receipt:"failure/original236/LEAN_VERIFICATION.redacted.json",
 original236_raw_log:"failure/original236/compile.log",original236_unique_cost:"failure/original236/UNIQUE_RUN_COST.json",original236_Root_intake:"failure/original236/ROOT_FAILURE_INTAKE.json"};
 for(const[k,p]of Object.entries(bindings)){if(typeof files[p]!=="string")throw Error("missing "+p);input.pins[k]=pin(files[p]);input.pin_paths[k]=p;}
 input.pins.source_peer_descriptor=null;input.pins.source_peer_readback=null;input.pins.source_peer_member_index=null;
 input.pin_paths.source_peer_descriptor=null;input.pin_paths.source_peer_readback=null;input.pin_paths.source_peer_member_index=null;
 put("INPUT_BINDINGS.json",json(input));
 const metadataPaths=["CURRENT_SOURCE_AUTHORITY.json","ORIGINAL236_FAILURE_CLOSURE.REQUIRED.json","CURRENT_PREPARATION_ACCOUNTING.json","BASELINE_ACTUAL_CONTROL_BINDINGS.json","SOURCE_IMPORT_CLOSURE.json","QUERY_INVENTORY.json","PREPARATION_SCOPE.json","CURRENT_CONTROL_REVIEW.REQUIRED.json","ACTIVATION.TEMPLATE.json","INPUT_BINDINGS.json"];
 const metadataDelta={schema:"p196-sole236r1-final-binding-metadata-delta-v1",baseline_descriptor:C.previousControlDescriptor,
 documents:metadataPaths.map(path=>({path,before_pin:pin(base[path]),after_pin:pin(files[path]),...metadataDelta236(base[path],files[path])})),
 qualification:"Final source/genuine receipt/full failure/current observed lower-bound bindings and dependent pins only. Historical nested documents remain exact. No native authority enabled."};
 put("EXACT_METADATA_DELTA.json",json(metadataDelta));
 return{files,history,changed,target,controllerDelta,metadataDelta,metadataPaths,authority,closedFailure,account,baseline,scope,input,template};
}
