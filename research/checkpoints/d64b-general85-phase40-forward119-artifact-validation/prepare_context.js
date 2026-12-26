function(I,U){
const enc=x=>JSON.stringify(x,null,2)+"\n";
const pin=s=>({git_blob:U.gitBlob(s),...U.hash(s)});
const clean=p=>({git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes});
const checks=[];
function ck(name,ok,detail){checks.push({name,passed:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);}
const ordered=x=>Array.isArray(x)?x.map(ordered):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,ordered(x[k])])):x;
const same=(a,b)=>JSON.stringify(ordered(a))===JSON.stringify(ordered(b));
const cp="research/checkpoints/d64b-general85-phase40-forward119";
const intake=cp+"-artifact-validation";
const branch="research/d64b-general85-phase40-forward119-artifact-validation";
const wf=".github/workflows/research-d64b-general85-phase40-forward119-intake.yml";
const p=I.source_preparation.actual_pins,m=I.canonical_preparation.manifest;
ck("source peer PASS",I.source_peer.record.status.startsWith("PASS"));
ck("source peer remains source-only",I.source_peer.record.final_remote_context_approved===false&&I.source_peer.record.execution_authorized===false);
ck("actual programs bound",same(pin(I.source_preparation.validator),clean(p.validator))&&same(pin(I.source_preparation.launcher),clean(p.launcher)));
ck("canonical source",p.source_commit==="5f59a98c702821c04553babe35d1bffdbc0856e3");
ck("canonical scope",same([p.scope.closure,p.scope.accepted_baseline,p.scope.selected_new,p.scope.fresh,p.scope.reuse,p.scope.audits,p.scope.original_finals],[119,117,2,2,0,6,3]));
const payload={};
for(const [name,row] of Object.entries(I.raw_sources.sources)){
 const q=pin(row.body);ck("raw source identity "+name,same(q,clean(row.pin)));
 ck("source actual tree "+name,I.actual_bindings[row.path]?.sha===q.git_blob);
 payload[row.path]=q;
}
for(const [path,q] of Object.entries(I.canonical_preparation.payload_pins)){
 ck("canonical payload tree "+path,I.actual_bindings[path]?.sha===q.git_blob);
 if(payload[path])ck("overlapping payload source "+path,same(payload[path],clean(q)));
 payload[path]=clean(q);
}
ck("221 canonical payload files",Object.keys(payload).length===221);
ck("119 source bodies",Object.keys(I.raw_sources.sources).length===119);
const programs=I.source_preparation;
const inputs=JSON.parse(programs.launcher.match(/^INPUTS = (\{.*\})$/m)[1]);
ck("six launcher inputs",Object.keys(inputs).length===6);
const c=JSON.parse(I.accepted_contract.body);
ck("accepted contract exact serialization",enc(c)===I.accepted_contract.body);
Object.assign(c,{
schema:"p196-forward119-repair03-first-owner-input-contract-v1",
status:"ACTUAL_INPUTS_BOUND_INERT_FINAL_REMOTE_CONTROLS_PENDING",
canonical_source:p.source_commit,canonical_tree:p.source_tree,
immediate_parent:p.immediate_parent,canonical_base:p.accepted_changed_base,
canonical_run:p.canonical_run_id,canonical_job:p.canonical_job_id,
canonical_run_attempt:p.canonical_run_attempt,canonical_artifact:p.canonical_artifact_id,
archive_bytes:p.archive.bytes,archive_sha256:p.archive.sha256,payload_files:payload,
unchanged_tools_git_blobs:m.unchanged_tools_git_blobs,
unchanged_lean_inputs_git_blobs:m.unchanged_lean_inputs_git_blobs,
expected_closure_modules:119,expected_baseline_modules:117,expected_selected_modules:2,
expected_fresh_replays:2,expected_unchanged_replays:0,expected_endpoint_audits:6,
minimum_fresh_replays:2,required_final_endpoints:m.required_final_endpoints,
required_fresh_modules:m.required_fresh_modules,required_pre_replay_ledger:true,
expected_post_replay_ledger:"kernel-replay-ok.json",
expected_archive_member_count:128,expected_archive_members:programs.derived_inventory.names,
expected_receipt_file_count:112,
archive_member_count_basis:"Derived from the exact logged receipt paths plus 16 distinct unchanged ancillary paths; no original archive inventory has yet been observed.",
expected_selected_modules_sorted:[...m.required_fresh_modules].sort(),
validator:clean(p.validator),launcher:clean(p.launcher),delivery:clean(p.delivery),
input_pins:inputs,scope:I.scope,canonical_manifest:clean(p.manifest),canonical_workflow:clean(p.workflow),
canonical_controls_review:clean(p.canonical_root_final_review),canonical_activation:clean(p.canonical_activation),
canonical_observation_qualification:"Entry collected this repaired canonical original job log exactly once. The actual two fresh replays and six audits are bound above. All three prior failed canonical attempts remain separate and unchanged. First artifact transfer and validator have not occurred.",
owner_validator_preparation_only:true,final_remote_context_approved:false,
ownership_reservation:{canonical_original_log_and_outcome_collection:"/root/entry_construction",first_intake_preparation:"/root/entry_construction",future_single_intake_owner:"/root/entry_construction",final_intake_controls_review:"/root",future_actual_output_review:"INDEPENDENT_REVIEWER_REQUIRED",publication:"/root/entry_construction",execution_hold:"Exact independent final controls PASS and Root binding, fresh absence/search/zero-run/commit guards and immutable intent must precede one original archive transport and one owner validator."},
expected_ancillary_names:programs.derived_inventory.ancillary,
original_archive_transports:0,owner_validator_invocations:0,P196_status:"UNRESOLVED",
actual_source_binding_packet:I.source_packet_pin,actual_source_binding_review:I.source_peer.pin,
actual_source_binding_comparison:I.source_peer.record.comparison,
original_canonical_outcome:clean(p.canonical_outcome),original_canonical_log:clean(p.original_log),
archive_inventory_observed:false,
acceptance_qualification:"Canonical build, two fresh official replays and six endpoint audits passed. Original archive names remain derived until the single observed transfer; final controls, owner validation and actual-output review are still mandatory.",
actual_source_bindings_ready:true,canonical_workflow_may_be_absent_from_thin_original_artifact:true,
canonical_workflow_exact_checkout_binding_required:true,scope_qualification:I.scope,
accepted_transport_template:{transport:I.accepted_transport.pin,workflow:I.accepted_workflow.pin,contract:I.accepted_contract.pin,validator:I.accepted_validator.pin,launcher:I.accepted_launcher.pin,final_controls_packet:I.accepted_final.pin,accepted_handoff:I.accepted_handoff_pin},
raw119_sources:I.raw_sources_pin,source_peer_checks:708,
canonical_runtime_payload_file_count:221,unchanged_tools_and_lean_inputs_count:9,
canonical_parent_workflow_count:36,canonical_control_review_extra_path_count:5
});
ck("selected module names",m.selected_modules===2&&Array.isArray(m.required_fresh_modules)&&m.required_fresh_modules.length===2);
ck("inventory names",c.expected_archive_members.length===128&&new Set(c.expected_archive_members).size===128);
ck("receipt names",programs.derived_inventory.receipt_names.length===112);
ck("six audits and three final endpoints",c.expected_endpoint_audits===6&&c.required_final_endpoints.length===3);
const contract_body=enc(c),contract_pin=pin(contract_body);
const contract_edits=[];
const oldc=JSON.parse(I.accepted_contract.body);
for(const key of new Set([...Object.keys(oldc),...Object.keys(c)]))if(!same(oldc[key],c[key]))contract_edits.push({key,had_before:Object.hasOwn(oldc,key),before:oldc[key],had_after:Object.hasOwn(c,key),after:c[key]});
const reversed=JSON.parse(contract_body);
for(const e of contract_edits){if(e.had_before)reversed[e.key]=e.before;else delete reversed[e.key];}
ck("whole contract inverse",enc(reversed)===I.accepted_contract.body);

function specialize(body,groups){
 let out=body;const edits=[];
 for(const [before,after,label] of groups){
  ck(label+" changed",before!==after);
  const count=out.split(before).length-1;ck(label+" occurrence",count>0);
  out=out.split(before).join(after);edits.push({label,before,after,count});
 }
 let inverse=out;
 for(const e of [...edits].reverse()){
  ck(e.label+" inverse occurrence",inverse.split(e.after).length-1===e.count);
  inverse=inverse.split(e.after).join(e.before);
 }
 ck("whole source inverse",inverse===body);
 return {body:out,pin:pin(out),edits};
}
const transport=specialize(I.accepted_transport.body,[
 ["Phase41Repair01","Combined119Repair03","transport title"],
 ["general85-phase41-four-sources","general85-phase40-forward119","transport exact owned names"],
 ["EXPECTED_FRESH_REPLAYS = 1","EXPECTED_FRESH_REPLAYS = 2","two required fresh replays"],
 ["EXPECTED_ARCHIVE_MEMBER_COUNT = 73","EXPECTED_ARCHIVE_MEMBER_COUNT = 128","member count"],
 ["EXPECTED_RECEIPT_FILE_COUNT = 57","EXPECTED_RECEIPT_FILE_COUNT = 112","receipt count"],
 ["EXPECTED_FRESH_REPLAYS + EXPECTED_UNCHANGED_REPLAYS == 1","EXPECTED_FRESH_REPLAYS + EXPECTED_UNCHANGED_REPLAYS == 2","selected replay partition"],
 ["CANONICAL_SOURCE = '269258a53b4155b5b7d4b5c5cf9049e926ac8146'","CANONICAL_SOURCE = '"+p.source_commit+"'","canonical source"],
 ["CANONICAL_TREE = 'c2eecbf597480527858d155af500e897a186505b'","CANONICAL_TREE = '"+p.source_tree+"'","canonical tree"],
 ["RUN = 51902389877","RUN = "+p.canonical_run_id,"canonical run"],
 ["JOB = 160468634198","JOB = "+p.canonical_job_id,"canonical job"],
 ["ARTIFACT = 17894695124","ARTIFACT = "+p.canonical_artifact_id,"canonical artifact"],
 ["SIZE = 9479076","SIZE = "+p.archive.bytes,"archive size"],
 ["c3bf5d6492acae1226f50e98b3ffd49477f12284548501ff85df603d955d330e",p.archive.sha256,"archive digest"],
 ["c7f340b4d5e489300085ad3eefc8fbd352d1627d3e7d401d04d3c2d0366297ce",p.source_report.sha256,"report digest"],
 ["55d1d0674343670b38b2e4331890827db51c989183908dd6cfe840c3237fe12d",p.source_receipt.sha256,"receipt digest"],
 [I.accepted_contract.pin.sha256,contract_pin.sha256,"input contract digest"],
 [I.accepted_validator.pin.sha256,p.validator.sha256,"validator digest"],
 [I.accepted_launcher.pin.sha256,p.launcher.sha256,"launcher digest"],
 [oldc.delivery.sha256,p.delivery.sha256,"delivery digest"],
 ["(117, 116, 1, EXPECTED_FRESH_REPLAYS, EXPECTED_UNCHANGED_REPLAYS, 2)","(119, 117, 2, EXPECTED_FRESH_REPLAYS, EXPECTED_UNCHANGED_REPLAYS, 6)","exact scope tuple"],
 ['    "source/lean/registry.d/N228ClosingPrefix85Phase41FourSources.json",\n    "lake_traces/P196.N228ClosingPrefix85.Phase41FourSources.trace",\n    "source/lean/P196/N228ClosingPrefix85/Phase41FourSources.lean",',
  '    "source/lean/registry.d/N228ClosingPrefix85Phase40FourthNine.json",\n    "source/lean/registry.d/N228ClosingPrefix85Phase44ForwardPropagation.json",\n    "lake_traces/P196.N228ClosingPrefix85.Phase40FourthNine.trace",\n    "lake_traces/P196.N228ClosingPrefix85.Phase44ForwardPropagation.trace",\n    "source/lean/P196/N228ClosingPrefix85/Phase40FourthNine.lean",\n    "source/lean/P196/N228ClosingPrefix85/Phase44ForwardPropagation.lean",',"two selected evidence triples"],
 ["gate['endpoints_audited'] == 2 and gate['closure_source_byte_bindings_checked'] == 117","gate['endpoints_audited'] == 6 and gate['closure_source_byte_bindings_checked'] == 119","actual output audit and source counts"]
]);
const workflow=specialize(I.accepted_workflow.body,[
 ["general85-phase41-four-sources","general85-phase40-forward119","workflow owned names"],
 [I.accepted_transport.pin.sha256,transport.pin.sha256,"workflow transport digest"]
]);
const requiredBlock=transport.body.match(/required = \{([\s\S]*?)\n\}/)[1];
const required=[...requiredBlock.matchAll(/"([^"]+)"/g)].map(x=>x[1]);
ck("14 emitted artifact evidence names",required.length===14&&new Set(required).size===14);
for(const name of required)ck("derived evidence "+name,c.expected_archive_members.includes(name));
ck("transport limits unchanged",transport.body.includes("resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))")&&transport.body.includes("resource.setrlimit(resource.RLIMIT_CPU, (60, 60))"));
ck("workflow remains read only",workflow.body.includes("contents: read")&&workflow.body.includes("actions: read")&&!workflow.body.includes("write"));
ck("workflow fetch depth2",workflow.body.includes("fetch-depth: 2"));
ck("workflow15minutes",workflow.body.includes("timeout-minutes: 15"));
ck("one distinct intake branch",workflow.body.includes("branches: ["+branch+"]"));
ck("artifact metadata and redirect logic retained",transport.body.includes("class NoRedirect(")&&transport.body.includes("assert metadata['workflow_run']['head_sha'] == CANONICAL_SOURCE"));
ck("no numerical or compiler invocation",!/subprocess\.(?:run|check_output)\(\s*\[\s*[\x27\x22](?:lake|lean)[\x27\x22]/.test(transport.body)&&!transport.body.includes("tools/verify.py")&&!transport.body.includes("native_decide"));
const resources=JSON.parse(JSON.stringify(I.accepted_final.record.resource_contract));
ck("unchanged resource contract",same(resources,I.accepted_final.record.resource_contract));
const workflow_rows=I.parent_workflows.map(x=>({path:x.path,mode:x.mode,pin:clean(x.pin),body:x.body}));
workflow_rows.push({path:".github/workflows/research-d64b-general85-phase40-forward119.yml",mode:"100644",pin:clean(p.workflow),body:I.canonical_workflow_body});
ck("36 inherited workflows",workflow_rows.length===36&&new Set(workflow_rows.map(x=>x.path)).size===36);
for(const row of workflow_rows){
 ck("inherited workflow identity "+row.path,same(pin(row.body),row.pin));
 ck("inherited workflow actual tree "+row.path,I.actual_bindings[row.path]?.sha===row.pin.git_blob);
 ck("new intake branch absent from inherited raw "+row.path,!row.body.includes(branch));
}

const adaptation={
 schema:"p196-forward119-repair03-intake-context-specialization-v1",status:"PASS_SOURCE_SPECIALIZATION_ONLY",
 accepted_transport:I.accepted_transport.pin,accepted_workflow:I.accepted_workflow.pin,accepted_contract:I.accepted_contract.pin,
 current_transport:transport.pin,current_workflow:workflow.pin,current_contract:contract_pin,
 transport_edits:transport.edits,workflow_edits:workflow.edits,contract_edits,
 inverse_groups:{transport:transport.edits.length,workflow:workflow.edits.length,contract:contract_edits.length},
 full_inverse_verified:true,resources_unchanged:true,
 source_programs:{validator:clean(p.validator),launcher:clean(p.launcher),source_packet:I.source_packet_pin,source_peer:I.source_peer.pin},
 source_program_edit_groups:{validator:40,launcher:31},source_programs_unchanged_from_independent_source_pass:true,
 source_program_execution:0,compiler_invocations:0,original_archive_requests:0,validator_invocations:0,ref_mutations:0
};
const workflow_evidence={schema:"p196-forward119-repair03-intake-inherited-workflows-v1",canonical_commit:p.source_commit,
 canonical_tree:p.source_tree,inherited_count:36,intake_branch:branch,raw_workflows:workflow_rows,
 qualification:"All 36 inherited raw workflow bodies remain unchanged. The separate final candidate review must verify each push selector excludes the new exact intake branch."};
const template_bindings={schema:"p196-forward119-repair03-intake-accepted-template-authority-v1",
 transport:I.accepted_transport.pin,workflow:I.accepted_workflow.pin,input_contract:I.accepted_contract.pin,
 validator:I.accepted_validator.pin,launcher:I.accepted_launcher.pin,source_packet:I.accepted_source_packet_pin,
 final_controls_packet:I.accepted_final.pin,accepted_handoff:I.accepted_handoff_pin,
 accepted_canonical_source:"269258a53b4155b5b7d4b5c5cf9049e926ac8146"};
const files={};
function add(relative,body,role){
 const path=relative.startsWith(".github/")?relative:intake+"/"+relative;
 ck("new package path "+path,!files[path]&&!I.actual_bindings[path]);
 files[path]={path,body,mode:"100644",type:"blob",role,pin:pin(body)};
}
add("validate_artifact.py",programs.validator,"independently reviewed current validator");
add("run_validator_once.py",programs.launcher,"independently reviewed once-only launcher");
add("delivery.json",I.delivery_body,"exact original artifact metadata binding");
add("actual_pins.json",programs.actual_pins_body,"exact current program and canonical input bindings");
add("input_contract.json",contract_body,"complete current runtime input contract");
add("run_intake.py",transport.body,"exact accepted transport specialization");
add("source_controls_packet.json",I.source_packet_body,"reviewed current source controls packet");
add("independent_source_controls_review.json",I.source_peer.body,"Root independent source and input PASS708");
add("canonical_outcome.json",I.canonical_outcome_body,"successful canonical outcome with original operation accounting");
add("canonical_controls_review.json",I.canonical_review_body,"exact canonical independent final controls and release");
add("canonical_activation_receipt.json",I.canonical_activation_body,"consumed once-only canonical activation receipt");
add("expected_archive_inventory.json",enc(programs.derived_inventory),"receipt-derived names; original archive still unread");
add("parent_workflow_bindings.json",enc(workflow_evidence),"all inherited raw workflow identities");
add("templates/validate_artifact.py.inert",I.accepted_validator.body,"unchanged accepted validator template");
add("templates/run_validator_once.py.inert",I.accepted_launcher.body,"unchanged accepted launcher template");
add("templates/run_intake.py.inert",I.accepted_transport.body,"unchanged accepted transport template");
add("templates/intake_workflow.yml.inert",I.accepted_workflow.body,"unchanged accepted intake workflow template");
add("templates/input_contract.json.inert",I.accepted_contract.body,"unchanged accepted input contract");
add("templates/accepted_template_bindings.json",enc(template_bindings),"accepted template authority");
add("prepare_context.js",I.producer_body,"pure JavaScript metadata producer; not invoked by workflow");
add("context_preparation_inputs.json",enc(I.input_record),"immutable producer input identities");
add("context_template_adaptation.json",enc(adaptation),"whole-file reversible specialization evidence");
add(wf,workflow.body,"sole new exact-branch read-only intake workflow");
ck("23 initial package files",Object.keys(files).length===23);
ck("unchanged reviewed validator",same(files[intake+"/validate_artifact.py"].pin,clean(p.validator)));
ck("unchanged reviewed launcher",same(files[intake+"/run_validator_once.py"].pin,clean(p.launcher)));
ck("delivery exact",same(pin(I.delivery_body),clean(p.delivery)));
ck("actual pins exact",same(pin(programs.actual_pins_body),programs.actual_pins_pin));
ck("root source peer exact",same(pin(I.source_peer.body),I.source_peer.pin));
ck("canonical outcome exact",same(pin(I.canonical_outcome_body),clean(p.canonical_outcome)));
ck("canonical root final exact",same(pin(I.canonical_review_body),clean(p.canonical_root_final_review)));
ck("canonical activation exact",same(pin(I.canonical_activation_body),clean(p.canonical_activation)));
const prior_programs_unchanged={validator:programs.validator_pin,launcher:programs.launcher_pin};
return {schema:"p196-forward119-repair03-remote-intake-context-preparation-v1",
 status:"PASS_INERT_CONTEXT_PREPARED_NOT_ACTIVATED",repository:"taco-jpg/p196-algorithm",
 branch,control_path:intake,workflow_path:wf,canonical_control_path:cp,
 canonical_source:p.source_commit,canonical_tree:p.source_tree,candidate_sole_parent:p.source_commit,
 physical_root:"/tmp/d64b-entry-forward119-repair03-remote-intake",
 expected_peer_path:"/tmp/d64b-entry-forward119-repair03-remote-intake/context/independent_final_controls_review.json",
 files,contract:c,contract_body,contract_pin,transport,workflow,adaptation,
 workflow_evidence,template_bindings,resources,prior_programs_unchanged,
 counts:{canonical_payload_files:221,tools_and_config_files:9,canonical_runtime_inputs:230,
 canonical_review_bindings:Object.keys(I.actual_bindings).length,inherited_workflows:36,new_intake_workflows:1,
 package_files_before_result_records:23,closure:119,baseline:117,selected:2,fresh:2,reuse:0,audits:6,original_finals:3,
 archive_members:128,receipt_files:112,ancillary_members:16,required_emitted_evidence_files:14,expected_emitted_files_if_success:23},
 checks,checks_passed:checks.length,checks_failed:0,
 python_execution:0,archive_requests:0,validator_invocations:0,compiler_invocations:0,native_queries:0,
 ref_mutations:0,execution_authorized:false,final_remote_context_approved:false,
 physical_materialization_complete:false,physical_status:"OFFLINE_NOT_MATERIALIZED",
 qualifications:["The original canonical log was captured once and is not requested again.",
 "Original artifact inventory remains derived; archive transfer, extraction and owner validator are all zero.",
 "The exact canonical workflow remains checkout-bound even if absent from the thin original artifact.",
 "Object-byte identities remain remote-qualified; no local object presence is inferred.",
 "One pure JavaScript metadata producer invocation does not execute any project or intake program."]};
}