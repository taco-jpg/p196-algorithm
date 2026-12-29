function build228RepairControls(old,extra,repairRaw,peerRaw,C,H,exactJsonDelta){
 const j=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x));
 const fingerprintCache=new Map();const pin=s=>{if(!fingerprintCache.has(s))fingerprintCache.set(s,H.fingerprint(s));return fingerprintCache.get(s);};
 const prefix="reference/failed228/";
 const replacePaths=[
 "source/"+C.module+".lean.txt","HOSTED_RUNNER.py","HOSTED_WORKFLOW.yml.txt",
 "SOURCE_IMPORT_CLOSURE.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","PRESERVED_HISTORY.json",
 "CURRENT_ACCOUNTING_OBSERVATION.json","QUERY_INVENTORY.json","ACTIVATION.TEMPLATE.json","INPUT_BINDINGS.json",
 "COUNT_JOIN_EVIDENCE.json","ROOT_CURRENT_ACTOR_REQUIREMENT.json","EXACT_CONTROLLER_DELTA.json",
 "SETUP228_RECIPE.js","BUILD228_CONTROLS.js","BUILD228_METADATA.js","BIND228_LATE_LEDGER.js",
 "AUTHOR_CONTROL_CHECKS.js","AUTHOR_CONTROL_REPORT.json","AUTHOR_MANUAL_ASSESSMENTS.json",
 "PREFREEZE_ASSEMBLY_OBSERVATIONS.json","DATA_INPUT_RECIPE.json","README.md"];
 const f={},baselineMap={};
 for(const [path,s] of Object.entries(old)){
  const retained=replacePaths.includes(path)?prefix+path:path;
  f[retained]=s;baselineMap[path]={retained_path:retained,...pin(s)};
 }
 for(const [path,s] of Object.entries(extra))f[prefix+path]=s;
 f["reference/source_repair_peer/INDEPENDENT_SOURCE_DELTA_REVIEW.json"]=peerRaw.main;
 f["reference/source_repair_peer/COMPLETE.json"]=peerRaw.descriptor;
 f["reference/source_repair_peer/WHOLE_READBACK.json"]=peerRaw.readback;
 f["reference/source_repair_peer/FULL_PACKET.json"]=peerRaw.carrier;
 f["source_repair/PRIVATE_PROOF_DELTA.json"]=repairRaw.delta;
 f["source_repair/AUTHOR_REPAIR_REPORT.json"]=repairRaw.report;
 f["failure228/ACTUAL_COMPILE_FAILURE_HOOK.json"]=repairRaw.hook;
 f["failure228/FAILED_RUN_OBSERVATION.json"]=j(C.failure);
 f["BASELINE_ORIGINAL_BODY_MAP.json"]=j({schema:"p196-228r1-preserved-original72-bodies-v1",original_candidate:C.baseline,body_count:Object.keys(old).length,files:baselineMap,qualification:"Every original72-byte body is retained exactly at its mapped path; the originally failed source/controller/grant remain historical. No old suite is rerun."});
 const priorSource=JSON.parse(old["INPUT_BINDINGS.json"]).reused_source_peer;
 const composite={schema:"p196-228r1-composite-genuine-source-authority-v1",status:"GENUINE_CURRENT_SOURCE_ONLY_AUTHORITY_COMPOSITE",mathematical_author:"/root",reviewer:"/root/cap_continuation",current_source:C.repair.source,unchanged_full_literal_audit:C.repair.audit,prior_full_source:priorSource,current_private_repair:C.repair,prior_source_is_failed_preimage:true,old_statement_and_public_proof_unchanged:true,private_replacement_count:1,caller_premises_added:0,source_suite_rerun:0,native_admission:false,qualification:"The original116/18 review covers the unchanged full contract. The exact65/9 independent review covers Root's sole private finite-case proof repair. Both remain source-only; the failed prior compile is retained, not admitted."};
 f["COMPOSITE_SOURCE_AUTHORITY.json"]=j(composite);
 const oldr=old["HOSTED_RUNNER.py"],oldw=old["HOSTED_WORKFLOW.yml.txt"];
 const oldTargets=JSON.parse(oldr.match(/TARGETS = (\[[\s\S]*?\])\nSTANDARD_PINS/)[1]),targets=clone(oldTargets),t=targets[0];
 t.source_origin_handoff=C.repair.author_report.git_blob_sha1;t.source_origin_commit=C.repair.publication;
 const priorReviewCommit=t.source_review_commit;delete t.source_review_commit;
 t.source_prior_review_commit=priorReviewCommit;
 t.source_review_blob=C.repair.main.git_blob_sha1;
 t.source_peer_descriptor=C.repair.descriptor.git_blob_sha1;t.source_peer_readback=C.repair.readback.git_blob_sha1;
 t.source_repair_peer_carrier=C.repair.carrier.git_blob_sha1;
 t.source_prior_review_blob=priorSource.main.git_blob_sha1;
 t.source_prior_peer_descriptor=priorSource.descriptor.git_blob_sha1;
 t.source_prior_peer_readback=priorSource.readback.git_blob_sha1;
 t.source_review_publication_status="Current repair authority is exact whole-read immutable peer blobs; no unknown Root review commit is invented.";
 t.source_review_scope="228r1: exact prior Cap116/18 full17 authority plus genuine65/9 private-proof delta. Original failed228 source is historical only; current source remains uncompiled. No original26 consumer.";
 t.source_pin=[C.repair.source.bytes,C.repair.source.sha256];t.source_git_sha1=C.repair.source.git_blob_sha1;
 let r=oldr;const rops=[];
 const rep=(before,after,label,count)=>{const actual=r.split(before).length-1;if(actual!==count)throw Error("Runner occurrence "+label+" "+actual);r=r.split(before).join(after);rops.push({label,before,after,count});};
 rep('"""Sole generic228 survivor successor using33 original providers plus Root-admitted208 and221; no provider replay, repository build, ref write, or credential use."""','"""Sole generic228r1 private-proof repair with the same35 accepted providers; no provider replay, repository build, ref write, or credential use."""',"repair_scope_docstring",1);
 rep('PACKET = "'+C.baseline.root+'"','PACKET = "'+C.root+'"',"distinct_repair_packet",1);
 rep("TARGETS = "+JSON.stringify(oldTargets,null,2)+"\n","TARGETS = "+JSON.stringify(targets,null,2)+"\n","repaired_source_and_composite_authority",1);
 rep('"p196-small-low110-survivor-successor-core-hosted-native-result-v1"','"'+C.result_schema+'"',"distinct_repair_result_schema",1);
 rep("SMALL_LOW110_SURVIVOR_SUCCESSOR_CORE","SMALL_LOW110_SURVIVOR_SUCCESSOR_REPAIR01_CORE","distinct_repair_success_and_authority_status",2);
 f["HOSTED_RUNNER.py"]=r;
 let w=oldw;const wops=[];
 const wr=(before,after,label,count)=>{const actual=w.split(before).length-1;if(actual!==count)throw Error("Workflow occurrence "+label+" "+actual);w=w.split(before).join(after);wops.push({label,before,after,count});};
 wr("name: P196 sole small low110 survivor successor with admitted parent reuse","name: P196 sole small low110 survivor successor repair01 with admitted parent reuse","workflow_name",1);
 wr(C.baseline.root,C.root,"distinct_packet_trigger_and_environment",2);
 wr("p196-small-low110-survivor-successor-core-single-root-custody","p196-small-low110-survivor-successor-repair01-single-root-custody","distinct_concurrency_scope",1);
 wr("the sole small low110 survivor successor core","the sole small low110 survivor successor repair01 core","step_label",1);
 wr("p196-small-low110-survivor-successor-core-hosted",C.runtime_root,"distinct_runtime_and_evidence_root",2);
 wr(".github/workflows/p196-small-low110-survivor-successor-core-accepted.yml",C.workflow,"distinct_workflow_binding",1);
 wr("p196-small-low110-survivor-successor-core-native-","p196-small-low110-survivor-successor-repair01-native-","distinct_artifact_name",1);
 wr(pin(oldr).sha256,pin(r).sha256,"current_runner_sha",2);
 f["HOSTED_WORKFLOW.yml.txt"]=w;
 f["source/"+C.module+".lean.txt"]=repairRaw.source;
 const graph=JSON.parse(old["SOURCE_IMPORT_CLOSURE.json"]);
 graph.schema="p196-sole228r1-exact-unchanged-provider-closure-v1";graph.source=C.repair.source;
 graph.proof_only_successor={scope_id:C.scope_id,failed_source:C.failure.original_source,repair_source:C.repair.source,provider_graph_or_identity_changes:0,source_import_changes:0};
 graph.qualification="Same exact35-provider graph as the Root-reviewed original228 controller, with only the target proof source pin updated. All35 carrier rows,51 historical identities and62 parts remain unchanged. Original failed228 is not an accepted provider. No current restoration or native claim.";
 f["SOURCE_IMPORT_CLOSURE.json"]=j(graph);
 const closed=JSON.parse(old["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
 closed.provenance.graph=pin(f["SOURCE_IMPORT_CLOSURE.json"]);
 closed.qualification="Exact unchanged35 accepted provider rows,51 historical identities and62 parts from original228. Only graph-provenance metadata follows the target proof-only repair. No new physical restoration or provider execution.";
 f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]=j(closed);
 const query=JSON.parse(old["QUERY_INVENTORY.json"]);
 query.schema="p196-sole228r1-query-inventory-v1";query.source=C.repair.source;query.source_edited=true;
 query.private_proof_only_delta=C.repair.delta;query.public_statements_or_queries_changed=false;query.full_audit_changed=false;
 f["QUERY_INVENTORY.json"]=j(query);
 const observation=JSON.parse(old["CURRENT_ACCOUNTING_OBSERVATION.json"]);
 observation.schema="p196-sole228r1-root-observation-pending-failed228-full-receipt-v1";
 observation.status="OBSERVATION_ONLY_ORIGINAL228_FULL_WRAPPER_COST_PENDING";
 observation.known_lower_bound_seconds=C.prior_known_lower_bound;
 observation.pending_failed_native_events=[C.failure];
 observation.original228_cost_not_zeroed=true;observation.original228_leaf_charge_added=false;
 observation.qualification="The5553.3050077439926 closed observation precedes failed228. Its complete wrapper receipt/cost is still pending DATA recovery and is not zero. Root must bind that actual debit once and every later event before a fresh228r1 activation. The36.694869217 leaf must not be added separately. Exact total remains null plus original70705 UNQUANTIFIED.";
 f["CURRENT_ACCOUNTING_OBSERVATION.json"]=j(observation);
 const hist=JSON.parse(old["PRESERVED_HISTORY.json"]);
 hist.schema="p196-sole228r1-preserved-failed-preimage-and-accounting-v1";
 const event={kind:"original228_failed_source_compile_pending_full_wrapper_receipt",...C.failure};
 hist.events.push(event);hist.latest_observation=observation;
 hist.current228r1_scope={scope_id:C.scope_id,root:C.root,original_failed_control:C.baseline,current_repair:C.repair,provider_graph_unchanged:true,original_failed_f1_not_reused:true,fresh_authority_required:true};
 f["PRESERVED_HISTORY.json"]=j(hist);
 const actor={owner:"bowen",current_actual_owner:797,native_authority:false,task:null,fence:null,expiresAt:null,scope_id:C.scope_id,scope:"Fresh actual797 task/fence/expiry required for228r1. Original228 fence1 activation is consumed historical evidence only.",latest_known_lower_bound:C.prior_known_lower_bound,exact_total:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED",failed228_actual_wrapper_cost:null};
 f["ROOT_CURRENT_ACTOR_REQUIREMENT.json"]=j(actor);
 const activation=JSON.parse(old["ACTIVATION.TEMPLATE.json"]);
 activation.enabled=false;activation.status="DISABLED_SOLE228R1_CURRENT_REVIEW_ROOT797_AND_CLOSED228_RECEIPT_REQUIRED";activation.activation_id=null;
 activation.approved_preparation_commit=null;activation.current_control_review_pin=null;activation.approved_task_id=null;activation.task=null;
 activation.approved_runner_sha256=pin(r).sha256;activation.approved_workflow_sha256=pin(w).sha256;
 activation.closed_manifest_pin=[pin(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,pin(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256];
 activation.deduplication={no_other_selected_target_launch_active:false,no_observed_selected_target_acceptance:false,old70705_unknown_not_reinterpreted:true,selected_target_scope_checked:false};
 activation.prior_accounting.prior_consumed_seconds=null;activation.prior_accounting.all_column50_seconds=null;activation.prior_accounting.all_column50_known_lower_bound_seconds=null;
 activation.prior_accounting.historical_evidence.push(event);
 activation.latest_root_accounting_observation=observation;
 activation.activation_instructions="Disabled sole228r1 proof-repair retry only. Root must bind the complete original failed228 receipt and actual whole-wrapper debit once, retain the2621-byte log versus2620-byte stripped-excerpt qualification, supply a fresh current797 task/fence/expiry and unique activation, genuine current controls review, exact current ledger and deduplication. Do not reuse consumed original228 fence1/grant. Same35 providers/51 identities/62 parts and full17 literal with2+2 outputs. No provider or accepted stage repeats, no new original26 scope. Known5553.3050077439926 is only a pre-failed228 observation; exact totalnull and70705 UNKNOWN remain.";
 activation.scope_id=C.scope_id;activation.required_actual_actor=clone(C.current_actor);
 activation.reused_genuine_source_peer=composite;
 activation.executed_original228_baseline=C.baseline;activation.original228_failed_run=event;
 activation.required_original228_receipt_before_activation={raw_complete_receipt:null,actual_full_wrapper_seconds:null,actual_raw_compile_log:null,known_new_lower_bound_seconds:null,Root_binding_required:true,leaf_seconds_not_added:"36.694869217"};
 f["ACTIVATION.TEMPLATE.json"]=j(activation);
 const count=JSON.parse(old["COUNT_JOIN_EVIDENCE.json"]);
 count.schema="p196-sole228r1-unchanged-six-count-joins-v1";
 for(const g of count.gates){
  const lines=r.split("\n").map((line,n)=>({line,n})).filter(x=>x.line.includes(g.selector));
  if(lines.length!==1)throw Error("Nonunique count selector "+g.name);
  g.line=lines[0].n+1;g.text=lines[0].line;
 }
 count.all35_provider_rows_unchanged=true;count.all51_identity_rows_unchanged=true;count.all62_part_rows_unchanged=true;
 f["COUNT_JOIN_EVIDENCE.json"]=j(count);
 f["ACTIVATION_REQUIREMENTS.json"]=j({scope_id:C.scope_id,native_authority:false,required_before_activation:[
 "Genuine independent current228r1 control review bound to the exact new runner/workflow/input packet.",
 "Complete original52519490958 receipt and actual whole-wrapper cost bound; retain failed228 and add its charge exactly once.",
 "Current known lower bound includes failed228 and every later actual native event; exact total null plus70705 UNQUANTIFIED retained.",
 "Fresh active unexpired Root797 task/fence matching approved_task_id and a distinct unique activation. No original failed228 fence1/grant reuse.",
 "All35 admitted original objects restored exactly without provider compilation/replay;51 historical identities and62 part pins unchanged.",
 "Only repaired source1a17abdd and full unchanged audit a7a035a9 selected; public17 and2+2 query inventory exact."
 ],original_failed_leaf_seconds:"36.694869217",leaf_is_not_wrapper_charge:true,actual_failed_wrapper_receipt:null,actual_failed_wrapper_seconds:null,source_repair_authority:C.repair,baseline_control_authority:C.baseline});
 const input=JSON.parse(old["INPUT_BINDINGS.json"]);
 input.schema="p196-sole228r1-disabled-proof-repair-input-bindings-v1";input.status="DISABLED_GENUINE_CURRENT_CONTROL_REVIEW_AND_FAILED228_FULL_RECEIPT_REQUIRED";input.scope_id=C.scope_id;
 input.proposed_root=C.root;input.proposed_workflow=C.workflow;input.native_result_schema=C.result_schema;
 input.artifact_name_pattern="p196-small-low110-survivor-successor-repair01-native-{run_id}-{run_attempt}";
 input.pins.runner=pin(r);input.pins.workflow=pin(w);input.pins.activation_template=pin(f["ACTIVATION.TEMPLATE.json"]);
 input.pins.closed35=pin(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);input.pins.closure_graph=pin(f["SOURCE_IMPORT_CLOSURE.json"]);input.pins.source=C.repair.source;
 input.pins.current_actor_requirement=pin(f["ROOT_CURRENT_ACTOR_REQUIREMENT.json"]);
 input.pins.repair_source_peer=C.repair.main;input.pins.repair_peer_descriptor=C.repair.descriptor;input.pins.repair_peer_readback=C.repair.readback;input.pins.repair_peer_carrier=C.repair.carrier;
 input.pins.repair_delta=C.repair.delta;input.pins.repair_author_report=C.repair.author_report;input.pins.failed228_hook=C.failure.hook;
 input.pins.original228_control_peer=C.baseline.genuine_review;input.pins.original228_control_evidence=C.baseline.genuine_evidence;input.pins.original228_failed_activation=C.baseline.failed_activation;
 input.source_scope.source_edited=true;input.source_scope.current_proof_only_repair=true;input.source_scope.public_statement_changes=0;input.source_scope.full_audit_changes=0;
 input.reused_control_baseline={...C.baseline,executed:true,source_compile_outcome:"FAILED",mathematical_admission:false,old_genuine_control_review_reused:true,old1228_suite_rerun:0};
 input.reused_source_peer=composite;input.accounting=observation;
 input.authority={task:null,grant:null,activation_id:null,current_control_review:null,operative_ledger:null,original228_full_receipt:null,original228_whole_wrapper_seconds:null};
 input.required_actual_actor=clone(C.current_actor);input.original228_failure=event;
 input.qualification="Author DATA-only disabled228r1 proposal. Exact one-source proof repair and separate scoped controller retry; same17/full17,35 providers/51 identities/62 parts. No provider rebuild/replay, old suite, native/helper/controller/probe/ref action. Original228 failed source/controller/grant and unknown whole-wrapper charge remain preserved; Root alone may bind actual receipt/current ledger and fresh797 authority.";
 input.pin_paths={};
 for(const [name,p] of Object.entries(input.pins)){
  const matches=Object.entries(f).filter(([_,s])=>pin(s).git_blob_sha1===p.git_blob_sha1).map(([path])=>path);
  if(!matches.length)throw Error("Missing full input pin body "+name);
  const prefer=name==="source"?"source/"+C.module+".lean.txt":null;
  input.pin_paths[name]=prefer&&matches.includes(prefer)?prefer:matches[0];
 }
 f["INPUT_BINDINGS.json"]=j(input);
 const metadata=[];
 for(const path of ["SOURCE_IMPORT_CLOSURE.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","PRESERVED_HISTORY.json","CURRENT_ACCOUNTING_OBSERVATION.json","QUERY_INVENTORY.json","ACTIVATION.TEMPLATE.json","INPUT_BINDINGS.json","COUNT_JOIN_EVIDENCE.json","ROOT_CURRENT_ACTOR_REQUIREMENT.json"]){
  metadata.push({baseline_path:baselineMap[path].retained_path,current_path:path,...exactJsonDelta(old[path],f[path],H)});
 }
 const invert=(text,ops)=>[...ops].reverse().reduce((s,x)=>{if(s.split(x.after).length-1!==x.count)throw Error("Inverse preimage "+x.label);return s.split(x.after).join(x.before);},text);
 if(invert(r,rops)!==oldr||invert(w,wops)!==oldw)throw Error("Whole text inverse");
 f["EXACT_CONTROLLER_DELTA.json"]=j({schema:"p196-sole228r1-exact-proof-retry-controller-delta-v1",baseline:C.baseline,runner_operations:rops,workflow_operations:wops,metadata,whole_forward_inverse:true,only_source_proof_repaired:C.repair.delta,provider_rows_changed:0,identity_rows_changed:0,part_rows_changed:0,stage_parser_runtime_cleanup_resource_helper_functions_changed:0,old_failed_source_native_admission:false,new_native_authority:false});
 return {files:f,baselineMap,targets,runner_operations:rops,workflow_operations:wops,metadata,config:C,composite};
}
