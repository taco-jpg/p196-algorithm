
function buildSole222Controls(b,s,e,H) {
 const copy=x=>JSON.parse(JSON.stringify(x)),fmt=x=>JSON.stringify(x,null,2)+"\n";
 function apply(raw,ops,reverse=false){let out=raw;for(const o of reverse?[...ops].reverse():ops){const a=reverse?o.after:o.before,z=reverse?o.before:o.after;if(out.split(a).length-1!==o.count)throw Error("Exact span count "+o.label);out=out.split(a).join(z);}return out;}
 const sourcePin=H.fingerprint(s.source),auditPin=H.fingerprint(s.audit);
 const module="OneEightLow111FifteenThirteenMatchedAdvance",name="same_fifteen_nine_next_thirteen_matched_advance";
 const scope="fifteen-thirteen-matched-advance-core",packet="research/checkpoints/"+scope+"-hosted222",workflowPath=".github/workflows/p196-"+scope+"-accepted.yml";
 const target={
  module,source_origin_handoff:H.fingerprint(s.handoff).git_blob_sha1,
  source_review_commit:"56cd0d8694919110dd545994d3e47902ba8276ed",
  source_review_blob:H.fingerprint(s.peer).git_blob_sha1,
  source_review_scope:"Genuine independent123 current source/full literal comparisons plus14 proof/type assessments are reused. Only the unchanged original18 generic core is selected; no original26 wrapper exists in this source packet.",
  source_pin:[sourcePin.bytes,sourcePin.sha256],source_git_sha1:sourcePin.git_blob_sha1,
  source_imports:["HeadTenTransientReflectedCarries","OneEightLow111FifteenNineRepeatLower"],
  source_commands:["#check "+name,"#print axioms "+name],
  source_queries:[["check","P196.Research."+module+"."+name],["axioms","P196.Research."+module+"."+name]],
  audit_pin:[auditPin.bytes,auditPin.sha256],audit_git_sha1:auditPin.git_blob_sha1,
  audit_imports:[module],audit_commands:["#check literal_"+name,"#print axioms literal_"+name],
  audit_queries:[["check","P196.Research."+module+"LiteralAudit.literal_"+name],["axioms","P196.Research."+module+"LiteralAudit.literal_"+name]],
  literal_declarations:1
 };
 const oldRunner=b["HOSTED_RUNNER.py"],start=oldRunner.indexOf("TARGETS = "),end=oldRunner.indexOf("\nSTANDARD_PINS =",start);
 if(start<0||end<0)throw Error("Target constant boundaries");
 const runnerOps=[
  {label:"sole scope docstring",before:"Sole generic219 core",after:"Sole generic222 core",count:1},
  {label:"dedicated packet root",before:'PACKET = "research/checkpoints/fifteen-sixteen-first-return-core-hosted219"',after:'PACKET = "'+packet+'"',count:1},
  {label:"one exact Q13 target and complete queries",before:oldRunner.slice(start,end),after:"TARGETS = "+JSON.stringify([target],null,2),count:1},
  {label:"dedicated native receipt schema",before:"p196-fifteen-sixteen-first-return-core-hosted-native-result-v1",after:"p196-"+scope+"-hosted-native-result-v1",count:1},
  {label:"dedicated pass and grant scope identifiers",before:"FIFTEEN_SIXTEEN_FIRST_RETURN_CORE",after:"FIFTEEN_THIRTEEN_MATCHED_ADVANCE_CORE",count:2}
 ];
 const runner=apply(oldRunner,runnerOps),runnerPin=H.fingerprint(runner);
 const workflowOps=[
  {label:"scope human workflow title",before:"fifteen-sixteen first-return",after:"fifteen-thirteen matched-advance",count:1},
  {label:"scope step title",before:"sole fifteen-sixteen core",after:"sole fifteen-thirteen core",count:1},
  {label:"dedicated workflow packet working and artifact paths",before:"fifteen-sixteen-first-return-core",after:scope,count:7},
  {label:"dedicated packet generation",before:"hosted219",after:"hosted222",count:2},
  {label:"current exact runner SHA",before:H.fingerprint(oldRunner).sha256,after:runnerPin.sha256,count:2}
 ];
 const workflow=apply(b["HOSTED_WORKFLOW.yml.txt"],workflowOps),workflowPin=H.fingerprint(workflow);
 const graph=JSON.parse(b["SOURCE_IMPORT_CLOSURE.json"]);
 graph.schema="p196-fifteen-thirteen-matched-advance222-minimal-provider-closure-v1";graph.source=sourcePin;
 const closed=JSON.parse(b["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
 closed.target_order=[module];
 closed.provenance.graph=H.fingerprint(fmt(graph));


 const actual219=JSON.parse(e.admission219),actual218=JSON.parse(e.admission218);
 const history=JSON.parse(b["PRESERVED_HISTORY.json"]);
 history.schema="p196-fifteen-thirteen222-complete-preserved-history-v1";
 const lateEvents=[
  {kind:"actual218_component_admitted_unique_cost_bound",admission:H.fingerprint(e.admission218),run_id:actual218.native.run_id,actual_added_seconds:actual218.cost.actual_whole_wrapper_seconds,prior_known_lower_bound_seconds:"4964.8650550499926",new_known_lower_bound_seconds:"5019.1317522089926",already_counted_once:true,qualification:"Complete Root admission body is retained;218 is not a selected222 target or provider. No charge is added again at activation."},
  {kind:"actual219_component_admitted_unique_cost_bound",commit:"eb689da4f5f9e525e29af7c4086162d6bb401829",admission:H.fingerprint(e.admission219),run_id:actual219.native.run_id,actual_added_seconds:actual219.cost.actual_whole_wrapper_seconds,prior_known_lower_bound_seconds:"5019.1317522089926",new_known_lower_bound_seconds:"5079.4549824069926",already_counted_once:true,qualification:"Actual219 supplies only the executed controller baseline; its mathematical object is not a selected222 provider and no stage repeats."},
  {kind:"actual220_component_admitted_unique_cost_Root_report",commit:"3228685861f51a3a3409685dae7ce69ced461c80",actual_added_seconds:"53.719123895",prior_known_lower_bound_seconds:"5079.4549824069926",new_known_lower_bound_seconds:"5133.1741063019926",already_counted_once:true,authority:"Root current task message after220 admission; no raw220 receipt was parsed or reserialized by this preparer.",qualification:"220 is neither a target nor a provider here. Root must bind all subsequent actual costs in the fresh operative activation ledger."}
 ];
 history.events.push(...lateEvents);
 const latest={...history.latest_observation,known_lower_bound_seconds:"5133.1741063019926",native218_counted_once:true,native219_counted_once:true,native220_counted_once:true,fresh_activation_known_lower_bound_seconds:null,qualification:"Root's latest closed observation includes actual218,219,220 exactly once. Exact total remains null with permanent70705 UNQUANTIFIED remainder. This is historical observation, not a launch ledger; all later closed or unresolved events require fresh Root binding."};
 history.latest_observation=latest;
 history.actual219_control_baseline={preparation_commit:"8e0b7863052f630c5172b9c356ec259024635815",admission:H.fingerprint(e.admission219),genuine_current_control_peer:H.fingerprint(e.controlPeer219),mathematical_output_selected:false,provider_or_target_repeated:false};
 const template=JSON.parse(b["ACTIVATION.TEMPLATE.json"]);
 template.enabled=false;template.status="DISABLED_SOLE222_PROVIDER_COMPLETE_PENDING_CURRENT_REVIEW_AND_AUTHORITY";
 template.approved_runner_sha256=runnerPin.sha256;template.approved_workflow_sha256=workflowPin.sha256;template.target_order=[module];
 const closedRaw=fmt(closed),graphRaw=fmt(graph);
 template.closed_manifest_pin=[H.fingerprint(closedRaw).bytes,H.fingerprint(closedRaw).sha256];
 template.prior_accounting.historical_evidence=history.events;
 template.latest_root_accounting_observation=latest;
 template.activation_instructions="Disabled222 selects only unchanged original18 OneEightLow111FifteenThirteenMatchedAdvance and its complete one-literal audit. No original26 wrapper is selected. Direct imports197 ReflectedCarries and207 FifteenNineRepeatLower use the unchanged47-provider union,95 carrier parts and49 identities from actually admitted219 controls. Every recorded/selected/carrier/restored/finalized/grant count remains direct. No provider or accepted219 target stage may repeat. Fresh Root current-control review, task, grant, deduplication, activation and operative ledger are mandatory. Latest closed observation5133.1741063019926 already includes218,219,220 once; exact total remains null with70705 UNKNOWN. Later events cannot be omitted or zeroed. Optional helper, mandatory artifacts, gates and original charge scope remain unchanged.";
 const baselineDescriptor=JSON.parse(e.baselineDescriptor);
 const baselineReuse={
  baseline_runner:H.fingerprint(oldRunner),baseline_descriptor:H.fingerprint(e.baselineDescriptor),
  genuine_current_baseline_peer:H.fingerprint(e.controlPeer219),actual_baseline_admission:H.fingerprint(e.admission219),
  helper_definition_unchanged:true,post_finalize_call_unchanged:true,current222_control_review:null
 };
 template.approved_public_evidence_helper.current_reuse=baselineReuse;
 const templateRaw=fmt(template);
 const inputs=JSON.parse(b["INPUT_BINDINGS.json"]);
 inputs.schema="p196-fifteen-thirteen-matched-advance222-input-bindings-v1";
 inputs.proposed_root=packet;inputs.proposed_workflow=workflowPath;inputs.native_result_schema="p196-"+scope+"-hosted-native-result-v1";
 inputs.artifact_name_pattern="p196-"+scope+"-native-${{ github.run_id }}-${{ github.run_attempt }}";
 inputs.pins.runner=runnerPin;inputs.pins.workflow=workflowPin;inputs.pins.activation_template=H.fingerprint(templateRaw);
 inputs.pins.source=sourcePin;inputs.pins.full_literal_audit=auditPin;inputs.pins.source_handoff=H.fingerprint(s.handoff);
 inputs.pins.source_readback=H.fingerprint(s.peerReadback);
 inputs.pins.closed47=H.fingerprint(closedRaw);inputs.pins.closure_graph=H.fingerprint(graphRaw);
 inputs.pins.current_source_peer=H.fingerprint(s.peer);inputs.pins.source_peer_descriptor=H.fingerprint(s.peerDescriptor);inputs.pins.source_peer_readback=H.fingerprint(s.peerReadback);
 inputs.ordered_targets=[target];
 delete inputs.provider_selection.source219_imports;inputs.provider_selection.source222_imports=target.source_imports;
 inputs.reused_control_baseline={
  preparation_commit:"8e0b7863052f630c5172b9c356ec259024635815",
  runner:H.fingerprint(oldRunner),workflow:H.fingerprint(b["HOSTED_WORKFLOW.yml.txt"]),
  descriptor:H.fingerprint(e.baselineDescriptor),carrier:baselineDescriptor.carrier,readback:H.fingerprint(e.baselineReadback),
  genuine_current_control_review:H.fingerprint(e.controlPeer219),
  original_checks:604,original_assessments:12,old_suite_reruns:0,
  actual_admission_commit:"eb689da4f5f9e525e29af7c4086162d6bb401829",actual_admission:H.fingerprint(e.admission219),
  qualification:"Actual219 is the executed controller baseline only. Its mathematical output is not a selected222 provider. All native/query/runtime/resource/finalization/helper bodies remain unchanged; Root independently reviews this current narrow adapter."
 };
 inputs.reused_source_peer={
  commit:"56cd0d8694919110dd545994d3e47902ba8276ed",
  path:"research/checkpoints/fifteen-thirteen-matched-advance-source222/INDEPENDENT_SOURCE_REVIEW.json",
  ...H.fingerprint(s.peer),comparisons:123,manual_assessments:14,
  scope:"Complete genuine original18 source and full literal review reused; only this unchanged core is selected. No original26 wrapper exists.",
  descriptor:H.fingerprint(s.peerDescriptor),readback:H.fingerprint(s.peerReadback)
 };
 inputs.source_scope.source_readback_qualification="The exact whole source and all14 author packet bodies are bound by the genuine peer's complete readback. No distinct author-side readback locator is invented.";
 inputs.approved_public_evidence_helper.current_reuse=baselineReuse;
 inputs.accounting.latest_observed_known_lower_bound="5133.1741063019926";
 inputs.qualification="Complete disabled sole222 preparation. Same47 accepted providers,49 identities,95 ordered carrier parts and entire stage/cleanup/query/runtime/resource engine as admitted219. Genuine source peer123/14 is reused without rerun. Fresh Root current-control authority and actual launch ledger remain required. Latest closed220 cost is historical evidence only; all later costs and70705UNKNOWN survive.";


 const files={
  "HOSTED_RUNNER.py":runner,"HOSTED_WORKFLOW.yml.txt":workflow,
  "SOURCE_IMPORT_CLOSURE.json":graphRaw,"CLOSED_ACCEPTED_OBJECT_MANIFEST.json":closedRaw,
  "ACTIVATION.TEMPLATE.json":templateRaw,"INPUT_BINDINGS.json":fmt(inputs),"PRESERVED_HISTORY.json":fmt(history),
  ["source/"+module+".lean.txt"]:s.source,["source/"+module+"Audit.lean.txt"]:s.audit,
  "reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json":s.peer,
  "reference/source_peer/PEER_COMPLETE.json":s.peerDescriptor,
  "reference/source_peer/PEER_READBACK.json":s.peerReadback,
  "reference/source_peer/SOURCE_HANDOFF.json":s.handoff,
  "reference/baseline219/DESCRIPTOR.json":e.baselineDescriptor,
  "reference/baseline219/WHOLE_READBACK.json":e.baselineReadback,
  "reference/baseline219/INDEPENDENT_CONTROL_REVIEW.json":e.controlPeer219,
  "reference/baseline219/ROOT_COMPONENT_ADMISSION.json":e.admission219,
  "history/actual218/ROOT_COMPONENT_ADMISSION.json":e.admission218
 };
 for(const p of ["HOSTED_RUNNER.py","HOSTED_WORKFLOW.yml.txt","ACTIVATION.TEMPLATE.json","SOURCE_IMPORT_CLOSURE.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","INPUT_BINDINGS.json","PRESERVED_HISTORY.json"])files["reference/baseline219/"+p]=b[p];
 for(const p of ["ACCEPTED_OBJECT_IDENTITIES_49.json","STANDARD_LIBRARY_PINS.json","PUBLIC_EVIDENCE_EXPORT.py","reference/SHARED_LEAF_FAILURE_EXCERPT.py","reference/approved_helper/ROOT_INDEPENDENT_HELPER_REVIEW.json","accepted207/ROOT_COMPONENT_ADMISSION.json","accepted207/LEAN_VERIFICATION.redacted.json","accepted207/OBJECT_TRANSPORT.json","accepted207/PROVIDER_CARRIER_DATA_BINDING.json","accepted207/source/OneEightLow111FifteenNineRepeatLower.lean.txt","history/actual215/ORIGINAL_FAILED_CONTROL_RECEIPT.json","history/actual215/ROOT_COUNT_CORRECTION_REVIEW.json"])files[p]=b[p];
 const M=new Function(b["review_tools/METADATA_ADAPTER.js"]+"\nreturn createMetadataTools;")()(H);
 const metadata={};
 for(const p of ["SOURCE_IMPORT_CLOSURE.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","ACTIVATION.TEMPLATE.json","INPUT_BINDINGS.json","PRESERVED_HISTORY.json"]){
  const before=JSON.parse(b[p]),after=JSON.parse(files[p]),ops=M.diff(before,after);
  const beforeShape=M.shape(before),afterShape=M.shape(after);
  const forward=M.apply(b[p],ops,afterShape),inverse=M.apply(files[p],ops,beforeShape,true);
  if(forward!==files[p]||inverse!==b[p])throw Error("Metadata whole inverse "+p);
  metadata[p]={before_path:"reference/baseline219/"+p,after_path:p,before:H.fingerprint(b[p]),after:H.fingerprint(files[p]),operations:ops,before_key_order_shape:beforeShape,after_key_order_shape:afterShape,whole_forward:true,whole_inverse:true};
 }
 const delta={schema:"p196-sole222-exact-adapter-v1",status:"DISABLED_DATA_ONLY",baseline_preparation:"8e0b7863052f630c5172b9c356ec259024635815",actual_baseline_admission:"eb689da4f5f9e525e29af7c4086162d6bb401829",runner:{before:H.fingerprint(oldRunner),after:runnerPin,groups:runnerOps,group_count:runnerOps.length,whole_forward:apply(oldRunner,runnerOps)===runner,whole_inverse:apply(runner,runnerOps,true)===oldRunner},workflow:{before:H.fingerprint(b["HOSTED_WORKFLOW.yml.txt"]),after:workflowPin,groups:workflowOps,group_count:workflowOps.length,whole_forward:apply(b["HOSTED_WORKFLOW.yml.txt"],workflowOps)===workflow,whole_inverse:apply(workflow,workflowOps,true)===b["HOSTED_WORKFLOW.yml.txt"]},metadata,unchanged_scope:"Selected47 original objects, recorded49 identities,95 ordered carrier parts, runtime, native stage, cleanup, query parser, same-object check, allowed axioms, finalization, measured limits, failure hook and optional evidence helper are unchanged. Only current target/source/query/scope and truthful authority/history metadata adapt.",executions:{native:0,controller:0,helper:0,provider_compile:0,provider_replay:0,source_proof_suite:0,old_control_suite:0,probe:0,ref_mutation:0}};
 files["EXACT_CONTROLLER_DELTA.json"]=fmt(delta);
 files["review_tools/METADATA_ADAPTER.js"]=b["review_tools/METADATA_ADAPTER.js"];
 files["review_tools/APPLY_EXACT_SPANS.js"]=b["review_tools/APPLY_EXACT_SPANS.js"];
 files["review_tools/HASH_HELPERS.js"]=b["review_tools/HASH_HELPERS.js"];
 return {files,delta,target,packet,workflowPath,latest};
}
